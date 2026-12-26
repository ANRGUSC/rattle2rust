import Lean
import BvKernelCore

/-! `bv_kernel`: `bv_decide` without the native axiom.

The preprocessing and reflection are Lean's own `bv_normalize` and
`BVLogicalExpr` reflection (both emit ordinary proof terms). CaDiCaL then only
*suggests* a refutation: its trimmed LRAT hints become a proof term whose
clauses are implications between literal equations, checked by the kernel, and
the kernel itself re-runs the bit-blaster (`BVK.check`). Nothing in this file is
trusted; a wrong certificate makes the kernel reject the theorem. -/
namespace BVK
open Lean Meta Elab Tactic
open Lean.Meta.Tactic.BVDecide
open Std.Tactic.BVDecide

initialize registerTraceClass `bv_kernel
initialize registerTraceClass `bv_kernel.goal

register_option bv_kernel.timeout : Nat := {
  defValue := 30
  descr := "seconds allowed for one run of the SAT solver in bv_kernel" }

register_option bv_kernel.expand : Bool := {
  defValue := true
  descr := "expand products of two variables when congruence is not enough" }

/-- A used clause: an original one or a learned one with its hints. -/
structure Learned where
  id : Nat
  lits : List Nat
  hints : Array Nat

private def toLit (i : Int) : Nat := if i > 0 then 2*(i.natAbs-1) else 2*(i.natAbs-1)+1
private def nl (l : Nat) : Nat := if l % 2 == 0 then l+1 else l-1

/-- Run the solver; `none` means satisfiable. -/
def solve (nv : Nat) (cls : Array (List Nat)) (opts : Array String) (cap : Nat) :
    CoreM (Option (Array Learned)) :=
  IO.FS.withTempFile fun h cnf => IO.FS.withTempFile fun _ prf => do
    let mut buf := s!"p cnf {nv} {cls.size}\n"
    for c in cls do
      for l in c do
        buf := buf ++ (if l % 2 == 0 then "" else "-") ++ toString (l/2+1) ++ " "
      buf := buf ++ "0\n"
    h.putStr buf; h.flush
    if let some f ← IO.getEnv "BVK_DUMP" then IO.FS.writeFile f buf
    let cadical := (← IO.appPath).parent.get! / "cadical"
    let t := min cap (bv_kernel.timeout.get (← getOptions))
    let out ← External.runInterruptible t { cmd := cadical.toString, args :=
      #[cnf.toString, prf.toString, "-t", toString t, "--lrat", "--quiet", "--binary=1"] ++ opts }
    let .success out := out | throwError "bv_kernel: SAT solver timed out after {t} s"
    if out.stdout.startsWith "s SATISFIABLE" then return none
    unless out.stdout.startsWith "s UNSATISFIABLE" do
      throwError "bv_kernel: solver failed\n{out.stdout}{out.stderr}"
    let acts ← LratCert.load prf false
    let mut res := #[]
    for a in acts do
      match a with
      | .addEmpty id hs => res := res.push ⟨id, [], hs⟩; break
      | .addRup id c hs =>
        res := res.push ⟨id, c.toList.map toLit, hs⟩
        if c.isEmpty then break
      | .addRat id c _ hs rh =>
        unless rh.isEmpty do throwError "bv_kernel: RAT step in certificate"
        res := res.push ⟨id, c.toList.map toLit, hs⟩
      | .del _ => pure ()
    return some res

/-- Keep the steps that the empty clause depends on; also return used originals. -/
def trim (nOrig : Nat) (steps : Array Learned) : Array Learned × Array Bool := Id.run do
  let some last := steps.back? | return (#[], #[])
  let mut used : Std.HashSet Nat := ({} : Std.HashSet Nat).insert last.id
  let mut orig := Array.replicate (nOrig+1) false
  let mut keep := #[]
  for s in steps.reverse do
    if used.contains s.id then
      keep := keep.push s
      for h in s.hints do
        if h ≤ nOrig then orig := orig.set! h true else used := used.insert h
  return (keep.reverse, orig)

/-! ### Proof terms -/
/-- "Literal `l` is false" with the valuation at outermost level 0. -/
@[inline] def litFalse (d l : Nat) : Expr :=
  mkApp3 (.const ``Eq [1]) (.const ``Bool []) (.app (.bvar (d-1)) (.lit (.natVal (l/2))))
    (.const (if l % 2 == 0 then ``Bool.false else ``Bool.true) [])

/-- Clause as implication, at depth `d`. -/
def clauseType (d : Nat) (c : List Nat) : Expr := go d c where
  go (d : Nat) : List Nat → Expr
    | [] => .const ``False []
    | l :: ls => .forallE `h (litFalse d l) (go (d+1) ls) .default

/-- Proof of a learned clause at depth `d` from hints (level, literals). -/
def stepProof (d : Nat) (c : List Nat) (hints : Array (Nat × List Nat)) : Except String Expr := do
  let mut env : Std.HashMap Nat Nat := {}
  let mut d' := d
  for l in c do
    env := env.insert l d'
    d' := d' + 1
  -- (type, value) of units derived in order
  let mut lets : Array (Expr × Expr) := #[]
  let mut fin : Option Expr := none
  for (lvl, ls) in hints do
    let mut piv : Option Nat := none
    let mut multi := false
    for l in ls do
      unless env.contains l do
        if piv.isSome && piv != some l then multi := true
        piv := some l
    if multi then throw "hint is not unit"
    match piv with
    | none =>
      fin := some <| ls.foldl (init := .bvar (d' - 1 - lvl)) fun e l => .app e (.bvar (d' - 1 - env[l]!))
      break
    | some p =>
      if env.contains (nl p) then continue
      let app := ls.foldl (init := Expr.bvar (d' - lvl)) fun e l =>
        .app e (if l == p then .bvar 0 else .bvar (d' - env[l]!))
      let b := Expr.app (.bvar (d'-1)) (.lit (.natVal (p/2)))
      let v := mkApp2 (.const (if p % 2 == 0 then ``flipF else ``flipT) []) b
        (.lam `y (litFalse d' p) app .default)
      lets := lets.push (litFalse d' (nl p), v)
      env := env.insert (nl p) d'
      d' := d' + 1
  let some f := fin | throw "hints give no conflict"
  let mut e := f
  for (t, v) in lets.reverse do
    e := .letE `u t v e true
  let mut k := d + c.length
  for l in c.reverse do
    k := k - 1
    e := .lam `h (litFalse k l) e .default
  return e

/-- Balanced core tree with its level-free expression. -/
partial def mkCore (leaves : Array (Nat × Nat × List Nat)) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then
    let (g, j, c) := leaves[lo]!
    let nat (n : Nat) : Expr := .lit (.natVal n)
    mkApp3 (.const ``Core.leaf []) (nat g) (nat j)
      (c.foldr (fun l e => mkApp3 (.const ``List.cons [0]) (.const ``Nat []) (nat l) e) (.app (.const ``List.nil [0]) (.const ``Nat [])))
  else
    let m := (lo + hi) / 2
    mkApp2 (.const ``Core.node []) (mkCore leaves lo m) (mkCore leaves m hi)

/-- Placeholder for the core constant inside the refutation. -/
def coreMark : Core := .leaf 0 0 []

/-- Build `fun α (h : CoreT α core) => ... : False`. -/
def refutation (core : Expr) (leaves : Array (Nat × Nat × List Nat)) (ids : Array Nat)
    (steps : Array Learned) : Except String Expr := do
  let ct (d : Nat) (e : Expr) := mkApp2 (.const ``CoreT []) (.bvar (d-1)) e
  let mut lets : Array (Expr × Expr) := #[]
  let mut d := 2
  let mut lvl : Std.HashMap Nat (Nat × List Nat) := {}
  -- open the tree: stack of (level, expression, first leaf)
  let mut stack : Array (Nat × Expr) := #[(1, core)]
  let mut i := 0
  while !stack.isEmpty do
    let (l, e) := stack.back!
    stack := stack.pop
    if e.isAppOf ``Core.leaf then
      let c := leaves[i]!.2.2
      lets := lets.push (clauseType d c, .bvar (d-1-l))
      lvl := lvl.insert ids[i]! (d, c)
      i := i+1; d := d+1
    else
      let L := e.appFn!.appArg!; let R := e.appArg!
      let pr (n : Name) (h : Nat) (d : Nat) := mkApp3 (.const n []) (ct d L) (ct d R) (.bvar (d-1-h))
      lets := lets.push (ct d L, pr ``And.left l d)
      lets := lets.push (ct (d+1) R, pr ``And.right l (d+1))
      stack := (stack.push (d+1, R)).push (d, L)
      d := d+2
  let mut final : Option Expr := none
  for s in steps do
    let mut hs := #[]
    for h in s.hints do
      let some x := lvl[h]? | throw "unknown hint"
      hs := hs.push x
    let p ← stepProof d s.lits hs
    if s.lits.isEmpty then final := some p; break
    lets := lets.push (clauseType d s.lits, p)
    lvl := lvl.insert s.id (d, s.lits)
    d := d+1
  let some f := final | throw "no empty clause"
  let mut e := f
  for (t, v) in lets.reverse do
    e := .letE `c t v e true
  let α := mkForall `v .default (.const ``Nat []) (.const ``Bool [])
  return .lam `α α (.lam `h (ct 1 (.const ``coreMark [])) e .default) .default

/-- Prove `e.Unsat`; `none` when the abstraction for this mode is satisfiable. -/
def proveUnsat (mode K W : Nat) (defs : List Def) (dsE : Expr) (bv : BVLogicalExpr) (e : Expr) : MetaM (Option Expr) := do
  let t0 ← IO.monoMsNow
  let (nv, gs) ← IO.lazyPure fun _ => groups mode K W defs bv
  let mut cls : Array (List Nat) := #[]
  let mut pos : Array (Nat × Nat) := #[]
  let mut gi := 0
  for g in gs do
    let mut j := 0
    for c in g do
      cls := cls.push c; pos := pos.push (gi, j); j := j+1
    gi := gi+1
  let t1 ← IO.monoMsNow
  let run (opts : Array String) : CoreM (Option (Array Learned × Array Bool × Nat)) := do
    -- expanded products rarely succeed slowly
    let some steps ← solve nv cls opts (if mode == 0 then 1000 else 8) | return none
    let (steps, orig) := trim cls.size steps
    return some (steps, orig, steps.foldl (fun n s => n + s.hints.size) 0)
  let some first ← run #["--unsat", "--shrink=3"] | return none
  let mut best := first
  -- the kernel pays per hint, the solver is cheap: look for a shorter refutation
  if best.2.2 > 8000 && (← IO.monoMsNow) - t1 < 4000 then
    for opts in [#["--chrono=0"], #[], #["--minimizedepth=10000", "--chrono=0", "--shrink=0"], #["--congruence=0", "--sweep=0"]] do
      if let some r ← run opts then if r.2.2 < best.2.2 then best := r
  let (steps, orig, hints) := best
  let t2 ← IO.monoMsNow
  let mut leaves := #[]
  let mut ids := #[]
  let mut last := 0
  for k in [0:cls.size] do
    if orig[k+1]! then
      let (g, j) := pos[k]!
      leaves := leaves.push (g - last, j, cls[k]!)
      ids := ids.push (k+1)
      last := g
  let core := mkCore leaves 0 leaves.size
  let ref ← ofExcept <| (refutation core leaves ids steps).mapError (s!"bv_kernel: {·}")
  let nat (n : Nat) : Expr := .lit (.natVal n)
  let bool : Expr := .const ``Bool []
  let base ← mkAuxDeclName `bv_kernel
  let dn := base ++ `core; let cn := base ++ `check; let rn := base ++ `ref; let un := base ++ `unsat
  let t3 ← IO.monoMsNow
  let add (d : Declaration) : MetaM Unit := do
    -- report kernel time and errors synchronously
    discard <| ofExceptKernelException ((← getEnv).toKernelEnv.addDeclCore 0 0 d none)
  let thm (n : Name) (type value : Expr) : Declaration :=
    .thmDecl { name := n, levelParams := [], type, value }
  addDecl <| .defnDecl { name := dn, levelParams := [], type := (.const ``Core []), value := core,
                            hints := .abbrev, safety := .safe }
  let core : Expr := .const dn []
  let chk := mkAppN (.const ``BVK.check []) #[nat mode, nat K, nat W, dsE, e, core]
  -- `check .. = check ..` against `check .. = true` makes the kernel evaluate by plain whnf
  let cd := thm cn (mkApp3 (.const ``Eq [1]) bool chk (.const ``Bool.true []))
    (mkApp2 (.const ``Eq.refl [1]) bool chk)
  let αt := mkForall `v .default (.const ``Nat []) bool
  let rd := thm rn (mkForall `α .default αt (mkForall `h .default
    (mkApp2 (.const ``CoreT []) (.bvar 0) core) (.const ``False []))) (ref.replace fun
      | .const ``coreMark _ => some core | _ => none)
  let ud := thm un (mkApp2 (.const ``UnsatD []) dsE e)
    (mkAppN (.const ``unsat_of_check []) #[nat mode, nat K, nat W, dsE, e, core, .const cn [], .const rn []])
  if (← isTracingEnabledFor `bv_kernel) then
    let t4 ← IO.monoMsNow
    add cd
    let t5 ← IO.monoMsNow
    add rd
    let t6 ← IO.monoMsNow
    trace[bv_kernel] "mode {mode}: {nv} vars, {cls.size} clauses, core {leaves.size}, {steps.size} steps, {hints} hints; blast {t1-t0} ms, solve {t2-t1} ms, build {t3-t2} ms, kernel check {t5-t4} ms, refutation {t6-t5} ms"
  -- the refutation is one long `let` chain; stack use is bounded by its length
  withOptions (fun o => maxRecDepth.set o (2^40)) do
    addDecl cd; addDecl rd; addDecl ud
  return some (.const un [])

theorem word_holds {f idx w} {e : BVExpr w} {t : BitVec w}
    (h : (BVExpr.var idx : BVExpr w).eval f = t) (he : e.eval f = t) : Def.Holds f (.word idx e) := h.trans he.symm
theorem ite_holds {f idx c w} {a b : BVExpr w} {c0 : Bool} {a0 b0 : BitVec w}
    (h : (BVExpr.var idx : BVExpr w).eval f = bif c0 then a0 else b0) (hc : c.eval f = c0)
    (ha : a.eval f = a0) (hb : b.eval f = b0) : Def.Holds f (.ite idx c a b) := by
  subst hc ha hb; exact h
theorem flag_holds {f idx} {c : BVLogicalExpr} {c0 : Bool}
    (h : (BVExpr.var idx : BVExpr 1).eval f = BitVec.ofBool c0) (hc : c.eval f = c0) :
    Def.Holds f (.flag idx c) := by subst hc; exact h

def Def.show : Def → String
  | .word i e => s!"var{i} := {e}"
  | .ite i c a b => s!"var{i} := if {c} then {a} else {b}"
  | .flag i c => s!"var{i} := {c}"

/-- A shared definition: data, its expression, and its proof once all atoms are known. -/
structure SharedDef where
  dfn : Def
  expr : Expr
  proof : ReifyM Expr

/-- Subterms of type `BitVec _` or `Bool` in post-order, with reference counts. -/
partial def subterms (roots : Array Expr) : MetaM (Array Expr × Std.HashMap USize Nat) := do
  let mut st : Array Expr × Std.HashMap USize Nat := (#[], {})
  for r in roots do st ← go r st
  return st
where
  key (e : Expr) : USize := unsafe ptrAddrUnsafe e
  go (e : Expr) (st : Array Expr × Std.HashMap USize Nat) : MetaM (Array Expr × Std.HashMap USize Nat) := do
    if let some n := st.2[key e]? then return (st.1, st.2.insert (key e) (n+1))
    let mut st := (st.1, st.2.insert (key e) 1)
    if e.isApp then
      for a in e.getAppArgs do
        if a.isApp || a.isFVar then
          let ty ← instantiateMVars (← inferType a)
          if ty.isAppOf ``BitVec || ty.isConstOf ``Bool then st ← go a st
    return (st.1.push e, st.2)

def share (roots : Array Expr) : LemmaM (Array SharedDef) := do
  let (order, cnt) ← subterms roots
  let mut out := #[]
  let pf (t : Expr) (ty : Expr) (p : Option Expr) : Expr := p.getD (mkApp2 (mkConst ``Eq.refl [1]) ty t)
  let bool := mkConst ``Bool
  for t in order do
    let many := cnt.getD (subterms.key t) 0 ≥ 2
    let clear : ReifyM Unit := modify fun s => { s with evalsAtCache := s.evalsAtCache.erase { expr := t } }
    match_expr t with
    | cond ty c a b =>
      unless ty.isAppOf ``BitVec do continue
      let some rc ← ReifiedBVLogical.of c | continue
      let some ra ← ReifiedBVExpr.of a | continue
      let some rb ← ReifiedBVExpr.of b | continue
      if h : rb.width = ra.width then
        let some at' ← ReifiedBVExpr.bitVecAtom t false | continue
        let .var idx := at'.bvExpr | continue
        modify fun s => { s with bvExprCache := s.bvExprCache.insert { expr := t } (some at') }
        let w := toExpr ra.width
        let ix := mkRawNatLit idx
        out := out.push {
          dfn := .ite idx rc.bvExpr ra.bvExpr (h ▸ rb.bvExpr)
          expr := mkApp5 (mkConst ``Def.ite) ix rc.expr w ra.expr rb.expr
          proof := do
            let f ← ReifyM.atomsAssignmentExpr
            let ha := pf t ty (← at'.evalsAtAtoms)
            return mkAppN (mkConst ``ite_holds) #[f, ix, rc.expr, w, ra.expr, rb.expr, c, a, b, ha,
              pf c bool (← rc.evalsAtAtoms), pf a ty (← ra.evalsAtAtoms), pf b ty (← rb.evalsAtAtoms)] }
    | _ =>
      unless many do continue
      let ty ← inferType t
      if ty.isAppOf ``BitVec then
        let some r ← ReifiedBVExpr.of t | continue
        match r.bvExpr with
        | .var _ | .const _ => continue
        | _ => pure ()
        let some at' ← ReifiedBVExpr.bitVecAtom t false | continue
        let .var idx := at'.bvExpr | continue
        modify fun s => { s with bvExprCache := s.bvExprCache.insert { expr := t } (some at') }
        let w := toExpr r.width
        let ix := mkRawNatLit idx
        out := out.push {
          dfn := .word idx r.bvExpr
          expr := mkApp3 (mkConst ``Def.word) ix w r.expr
          proof := do
            let f ← ReifyM.atomsAssignmentExpr
            clear
            let he := pf t ty (← r.evalsAtAtoms')
            clear
            let ha := pf t ty (← at'.evalsAtAtoms)
            return mkAppN (mkConst ``word_holds) #[f, ix, w, r.expr, t, ha, he] }
      else
        unless t.isAppOf ``BEq.beq || t.isAppOf ``BitVec.ult || t.isAppOf ``Bool.and do continue
        let some r ← ReifiedBVLogical.of t | continue
        let some at' ← ReifiedBVLogical.boolAtom t | continue
        let some pa ← ReifiedBVPred.boolAtom t | continue
        let .literal (.getLsbD (.var idx) 0) := at'.bvExpr | continue
        modify fun s => { s with
          bvLogicalCache := s.bvLogicalCache.insert { expr := t } (some at')
          bvPredCache := s.bvPredCache.insert { expr := t } (some pa) }
        let ix := mkRawNatLit idx
        out := out.push {
          dfn := .flag idx r.bvExpr
          expr := mkApp2 (mkConst ``Def.flag) ix r.expr
          proof := do
            let f ← ReifyM.atomsAssignmentExpr
            clear
            let hc := pf t bool (← r.evalsAtAtoms')
            clear
            let ob := mkApp (mkConst ``BitVec.ofBool) t
            return mkAppN (mkConst ``flag_holds) #[f, ix, r.expr, t,
              mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``BitVec) (mkNatLit 1)) ob, hc] }
  return out

/-- Reflect the hypotheses, blast, and close `g`. -/
def prove (g : MVarId) : ReifyM Unit := g.withContext do
  let hyps ← ReifyM.getHyps
  let act : LemmaM (Array SharedDef × Array SatAtBVLogical) := do
    let defs ← share (hyps.filterMap fun h => h.type.eq?.map (·.2.1))
    let mut sats := #[]
    for h in hyps do
      if let some r ← SatAtBVLogical.of h then sats := sats.push r
    return (defs, (← LemmaM.getLemmas) ++ sats)
  let ((defs, sats), _) ← StateRefT'.run act {}
  if h : sats.size = 0 then throwError "bv_kernel: no supported bit-vector hypotheses" else
  let sat ← sats[1...*].foldlM (init := sats[0]) SatAtBVLogical.and
  let atoms ← ReifyM.atoms
  let W := atoms.foldl (fun m a => max m a.1) 1
  let K := atoms.size
  let dT := mkConst ``Def
  let dsE := defs.foldr (fun d e => mkApp3 (mkConst ``List.cons [0]) dT d.expr e) (mkApp (mkConst ``List.nil [0]) dT)
  trace[bv_kernel] "{defs.size} shared definitions, {sats.size} facts"
  trace[bv_kernel.goal] "{String.intercalate "\n" (defs.toList.map (·.dfn.show))}\n{sat.bvExpr}"
  trace[bv_kernel.goal] "{hyps.map (·.type)}"
  for mode in (if bv_kernel.expand.get (← getOptions) then [0, 1] else [0]) do
    if let some h ← proveUnsat mode K W (defs.toList.map (·.dfn)) dsE sat.bvExpr sat.expr then
      let f ← ReifyM.atomsAssignmentExpr
      let mut hd := mkConst ``True.intro
      let mut rest := mkApp (mkConst ``List.nil [0]) dT
      let hold (l : Expr) := mkApp2 (mkConst ``DefsHold) f l
      for d in defs.reverse do
        hd := mkApp4 (mkConst ``And.intro) (mkApp2 (mkConst ``Def.Holds) f d.expr) (hold rest) (← d.proof) hd
        rest := mkApp3 (mkConst ``List.cons [0]) dT d.expr rest
      g.assign <| mkApp3 (mkConst ``Std.Tactic.BVDecide.Reflect.Bool.false_of_eq_true_of_eq_false)
        (mkApp2 (mkConst ``BVLogicalExpr.eval) f sat.expr) (← sat.satAtAtoms) (mkApp2 h f hd)
      return
  throwError "bv_kernel: the goal has a counterexample or needs facts about opaque products or divisions"

def bvKernel (g : MVarId) (cfg : Lean.Elab.Tactic.BVDecide.BVDecideConfig) : TermElabM Unit := do
  let ctx ← TacticContext.new "unused.lrat" cfg
  let params ← Grind.mkDefaultParams {}
  Grind.GrindM.run (params := params) <|
    Normalize.PreProcessM.run' ctx.preProcessContext (.mvarIdTarget g) do
      if ← Normalize.bvNormalize then return
      let epr := (← get).eprBvProblem
      let g' ← Normalize.PreProcessM.getTargetMVarId
      ReifyM.run (hypotheses := ← Normalize.PreProcessM.getHyps) (cfg := cfg) (epr := epr) do
        prove g'

/-! ### Forms that `bv_normalize` leaves alone -/
-- the instance is implicit, not inferred, so that any decidability proof matches
theorem ite_bool {α : Type} (b : Bool) {inst : Decidable (b = true)} (x y : α) :
    @ite α (b = true) inst x y = bif b then x else y := by cases b <;> simp
theorem ite_bool' {α : Type} (b : Bool) {inst : Decidable (b = false)} (x y : α) :
    @ite α (b = false) inst x y = bif b then y else x := by cases b <;> simp
theorem ite_eq_bv {α : Type} {w} (a b : BitVec w) {inst : Decidable (a = b)} (x y : α) :
    @ite α (a = b) inst x y = bif a == b then x else y := by by_cases h : a = b <;> simp [h]
theorem ite_ne_bv {α : Type} {w} (a b : BitVec w) {inst : Decidable (¬ a = b)} (x y : α) :
    @ite α (¬ a = b) inst x y = bif a == b then y else x := by by_cases h : a = b <;> simp [h]
theorem ite_lt_bv {α : Type} {w} (a b : BitVec w) {inst : Decidable (a < b)} (x y : α) :
    @ite α (a < b) inst x y = bif a.ult b then x else y := by
  cases h : a.ult b <;> simp_all [BitVec.ult_eq_decide, BitVec.lt_def] <;> omega
theorem ite_le_bv {α : Type} {w} (a b : BitVec w) {inst : Decidable (a ≤ b)} (x y : α) :
    @ite α (a ≤ b) inst x y = bif a.ule b then x else y := by
  cases h : a.ule b <;> simp_all [BitVec.ule_eq_decide, BitVec.le_def] <;> omega
theorem shl_toNat_mod (x y : BitVec 32) : x <<< (y.toNat % 32) = x <<< (y &&& 31#32) := by
  have : (y &&& 31#32).toNat = y.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  rw [← this]; rfl
theorem shr_toNat_mod (x y : BitVec 32) : x >>> (y.toNat % 32) = x >>> (y &&& 31#32) := by
  have : (y &&& 31#32).toNat = y.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  rw [← this]; rfl
theorem sshr_toNat_mod (x y : BitVec 32) :
    x.sshiftRight (y.toNat % 32) = x.sshiftRight' (y &&& 31#32) := by
  have : (y &&& 31#32).toNat = y.toNat % 32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  rw [← this]; rfl
theorem shl_toNat {w v} (x : BitVec w) (y : BitVec v) : x <<< y.toNat = x <<< y := rfl
theorem shr_toNat {w v} (x : BitVec w) (y : BitVec v) : x >>> y.toNat = x >>> y := rfl
theorem sshr_toNat {w v} (x : BitVec w) (y : BitVec v) : x.sshiftRight y.toNat = x.sshiftRight' y := rfl

theorem umod_and {w} (x y : BitVec w) (h : (!(y == 0#w) && (y &&& (y - 1#w)) == 0#w) = true) :
    x % y = x &&& (y - 1#w) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hp : y.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by simpa using e))
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · exact absurd (Subsingleton.elim y 0#0) h0
    · exact h
  have hs : (y - 1#w).toNat = y.toNat - 1 := by
    have h1w : (1#w).toNat = 1 := by simpa using hw
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1w]; omega), h1w]
  have hz : y.toNat &&& (y.toNat - 1) = 0 := by
    have := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_and, hs, BitVec.toNat_zero] at this
  obtain ⟨k, hk⟩ : ∃ k, y.toNat = 2 ^ k := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hp).mp hz
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and, hs, hk, Nat.and_two_pow_sub_one_eq_mod]

simproc umodPow2 ((_ : BitVec _) % (_ : BitVec _)) := fun e => do
  let_expr HMod.hMod _ _ _ _ x y := e | return .continue
  let some ⟨w, n⟩ ← getBitVecValue? y | return .continue
  unless n.toNat != 0 && n.toNat &&& (n.toNat - 1) == 0 do return .continue
  let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let r := toExpr (n - 1#w)
  let rhs ← mkAppM ``HAnd.hAnd #[x, r]
  return .visit { expr := rhs, proof? := some (mkApp4 (mkConst ``umod_and) (toExpr w) x (toExpr n) h) }

/-- High half of the 64-bit product. -/
def mulhu (x y : BitVec 32) : BitVec 32 := (x.zeroExtend 64 * y.zeroExtend 64).extractLsb' 32 32

private def runCore (ac : Bool) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext <| bvKernel g { acNf := ac }
  replaceMainGoal []

elab "bv_kernel_core" : tactic => runCore false
elab "bv_kernel_core_ac" : tactic => runCore true

macro "bv_kernel_shifts" : tactic => `(tactic| try simp only [BVK.ite_bool, BVK.ite_bool',
  BVK.umodPow2, BVK.ite_eq_bv, BVK.ite_ne_bv, BVK.ite_lt_bv, BVK.ite_le_bv,
  BVK.shl_toNat_mod, BVK.shr_toNat_mod,
  BVK.sshr_toNat_mod, BVK.shl_toNat, BVK.shr_toNat, BVK.sshr_toNat] at *)

/-- Kernel-only decision procedure for bit-vector goals: `bv_decide` without its
    native axiom. Products of two variables and divisions are compared by
    congruence; products are expanded only when that is not enough. -/
macro "bv_kernel" : tactic => `(tactic| (bv_kernel_shifts <;> (try simp only [BVK.mulhu] at *) <;> bv_kernel_core))
/-- `bv_kernel` after normalizing associative and commutative operations. -/
macro "bv_kernel_ac" : tactic => `(tactic| (bv_kernel_shifts <;> (try simp only [BVK.mulhu] at *) <;> bv_kernel_core_ac))
end BVK
