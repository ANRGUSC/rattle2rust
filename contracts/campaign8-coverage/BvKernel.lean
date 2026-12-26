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

register_option bv_kernel.timeout : Nat := {
  defValue := 60
  descr := "seconds allowed for one run of the SAT solver in bv_kernel" }

/-- A used clause: an original one or a learned one with its hints. -/
structure Learned where
  id : Nat
  lits : List Nat
  hints : Array Nat

private def toLit (i : Int) : Nat := if i > 0 then 2*(i.natAbs-1) else 2*(i.natAbs-1)+1
private def nl (l : Nat) : Nat := if l % 2 == 0 then l+1 else l-1

/-- Run the solver; `none` means satisfiable. -/
def solve (nv : Nat) (cls : Array (List Nat)) : CoreM (Option (Array Learned)) :=
  IO.FS.withTempFile fun h cnf => IO.FS.withTempFile fun _ prf => do
    let mut buf := s!"p cnf {nv} {cls.size}\n"
    for c in cls do
      for l in c do
        buf := buf ++ (if l % 2 == 0 then "" else "-") ++ toString (l/2+1) ++ " "
      buf := buf ++ "0\n"
    h.putStr buf; h.flush
    let cadical := (← IO.appPath).parent.get! / "cadical"
    let t := bv_kernel.timeout.get (← getOptions)
    let out ← External.runInterruptible t { cmd := cadical.toString, args :=
      #[cnf.toString, prf.toString, "--unsat", "--lrat", "--quiet", "--binary=1", "--shrink=3"] }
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
def proveUnsat (mode K W : Nat) (bv : BVLogicalExpr) (e : Expr) : MetaM (Option Expr) := do
  let t0 ← IO.monoMsNow
  let (nv, gs) ← IO.lazyPure fun _ => groups mode K W bv
  let mut cls : Array (List Nat) := #[]
  let mut pos : Array (Nat × Nat) := #[]
  let mut gi := 0
  for g in gs do
    let mut j := 0
    for c in g do
      cls := cls.push c; pos := pos.push (gi, j); j := j+1
    gi := gi+1
  let t1 ← IO.monoMsNow
  let some steps ← solve nv cls | return none
  let (steps, orig) := trim cls.size steps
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
  let hints := steps.foldl (fun n s => n + s.hints.size) 0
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
  let chk := mkAppN (.const ``BVK.check []) #[nat mode, nat K, nat W, e, core]
  -- `check .. = check ..` against `check .. = true` makes the kernel evaluate by plain whnf
  let cd := thm cn (mkApp3 (.const ``Eq [1]) bool chk (.const ``Bool.true []))
    (mkApp2 (.const ``Eq.refl [1]) bool chk)
  let αt := mkForall `v .default (.const ``Nat []) bool
  let rd := thm rn (mkForall `α .default αt (mkForall `h .default
    (mkApp2 (.const ``CoreT []) (.bvar 0) core) (.const ``False []))) (ref.replace fun
      | .const ``coreMark _ => some core | _ => none)
  let ud := thm un (Expr.app (.const ``BVLogicalExpr.Unsat []) e)
    (mkAppN (.const ``unsat_of_check []) #[nat mode, nat K, nat W, e, core, .const cn [], .const rn []])
  if (← isTracingEnabledFor `bv_kernel) then
    let t4 ← IO.monoMsNow
    add cd
    let t5 ← IO.monoMsNow
    add rd
    let t6 ← IO.monoMsNow
    trace[bv_kernel] "mode {mode}: {nv} vars, {cls.size} clauses, core {leaves.size}, {steps.size} steps, {hints} hints; blast {t1-t0} ms, solve {t2-t1} ms, build {t3-t2} ms, kernel check {t5-t4} ms, refutation {t6-t5} ms"
  addDecl cd; addDecl rd; addDecl ud
  return some (.const un [])

def prover : UnsatProver Unit := fun g r => do
  let atoms ← ReifyM.atoms
  let W := atoms.foldl (fun m a => max m a.1) 1
  let K := atoms.size
  let bv := r.satExpr.bvExpr
  for mode in [0, 1] do
    if let some h ← proveUnsat mode K W bv r.satExpr.expr then
      g.assign (← r.satExpr.proveFalse h)
      return .ok ()
  throwError "bv_kernel: the goal has a counterexample or needs facts about opaque products or divisions"

def bvKernel (g : MVarId) (cfg : Lean.Elab.Tactic.BVDecide.BVDecideConfig) : TermElabM Unit := do
  let ctx ← TacticContext.new "unused.lrat" cfg
  let params ← Grind.mkDefaultParams {}
  Grind.GrindM.run (params := params) <|
    Normalize.PreProcessM.run' ctx.preProcessContext (.mvarIdTarget g) do
      if ← Normalize.bvNormalize then return
      let epr := (← get).eprBvProblem
      let g' ← Normalize.PreProcessM.getTargetMVarId
      let r ← ReifyM.run (hypotheses := ← Normalize.PreProcessM.getHyps) (cfg := cfg) (epr := epr) do
        closeWithBVReflection g' prover
      match r with
      | .ok _ => return
      | .error _ => throwError "bv_kernel failed"

/-! ### Shift amounts written through `toNat` -/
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

private def runCore (ac : Bool) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext <| bvKernel g { acNf := ac }
  replaceMainGoal []

elab "bv_kernel_core" : tactic => runCore false
elab "bv_kernel_core_ac" : tactic => runCore true

macro "bv_kernel_shifts" : tactic => `(tactic| try simp only [BVK.shl_toNat_mod, BVK.shr_toNat_mod,
  BVK.sshr_toNat_mod, BVK.shl_toNat, BVK.shr_toNat, BVK.sshr_toNat] at *)

/-- Kernel-only decision procedure for bit-vector goals: `bv_decide` without its
    native axiom. Products of two variables and divisions are compared by
    congruence; products are expanded only when that is not enough. -/
macro "bv_kernel" : tactic => `(tactic| (bv_kernel_shifts; bv_kernel_core))
/-- `bv_kernel` after normalizing associative and commutative operations. -/
macro "bv_kernel_ac" : tactic => `(tactic| (bv_kernel_shifts; bv_kernel_core_ac))
end BVK
