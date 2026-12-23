import Source

namespace Campaign6

/-! An optional, more permissive path explorer. A branch is pruned only
when its condition has a provably input-independent constant value.
This admits fixed-count loops while rejecting input-dependent cycles
that cannot be exhausted by the bounded exploration. -/

def closedEval : Expr → Option W
  | .input _ => none
  | .lit n => some n
  | .op op x y => do
    let a ← closedEval x
    let b ← closedEval y
    return bin op a b
  | .ite c x y a b => do
    let l ← closedEval x
    let r ← closedEval y
    let yes ← closedEval a
    let no ← closedEval b
    return if cmp c l r then yes else no

theorem closedEval_correct (e : Expr) (v : W) (h : closedEval e = some v)
    (regs : RegFile) : eval regs e = v := by
  induction e generalizing v with
  | input => simp [closedEval] at h
  | lit n => simpa [closedEval, eval] using h
  | op op x y ihx ihy =>
    cases hx : closedEval x with
    | none => simp [closedEval, hx] at h
    | some a =>
      cases hy : closedEval y with
      | none => simp [closedEval, hx, hy] at h
      | some b =>
        have hv : bin op a b = v := by simpa [closedEval, hx, hy] using h
        rw [eval, ihx a hx, ihy b hy, hv]
  | ite c x y a b ihx ihy iha ihb =>
    cases hx : closedEval x with
    | none => simp [closedEval, hx] at h
    | some l =>
      cases hy : closedEval y with
      | none => simp [closedEval, hx, hy] at h
      | some r =>
        cases ha : closedEval a with
        | none => simp [closedEval, hx, hy, ha] at h
        | some yes =>
          cases hb : closedEval b with
          | none => simp [closedEval, hx, hy, ha, hb] at h
          | some no =>
            have hv : (if cmp c l r then yes else no) = v := by
              simpa [closedEval, hx, hy, ha, hb] using h
            rw [eval, ihx l hx, ihy r hy, iha yes ha, ihb no hb, hv]

def knownCmp (c : Cmp) (x y : Expr) : Option Bool := do
  let a ← closedEval x
  let b ← closedEval y
  return cmp c a b

theorem knownCmp_correct (c : Cmp) (x y : Expr) (b : Bool)
    (h : knownCmp c x y = some b) (regs : RegFile) :
    cmp c (eval regs x) (eval regs y) = b := by
  cases hx : closedEval x with
  | none => simp [knownCmp, hx] at h
  | some a =>
    cases hy : closedEval y with
    | none => simp [knownCmp, hx, hy] at h
    | some d =>
      have hb : cmp c a d = b := by simpa [knownCmp, hx, hy] using h
      rw [closedEval_correct x a hx regs, closedEval_correct y d hy regs, hb]

def symbolicBounded (p : List Inst) : Nat → Nat → (Nat → Expr) → Option Expr
  | 0, _, _ => none
  | fuel+1, pc, regs =>
    match p[pc]? with
    | none => none
    | some .ret => some (regs 10)
    | some (.alu op rd rs rhs) =>
      symbolicBounded p fuel (pc+1) (put regs rd (.op op (read regs (.lit 0) rs) (operandExpr regs rhs)))
    | some (.branch c rs rt dest) =>
      let x := read regs (.lit 0) rs
      let y := read regs (.lit 0) rt
      match knownCmp c x y with
      | some yes => symbolicBounded p fuel (if yes then dest else pc+1) regs
      | none => do
        let yes ← symbolicBounded p fuel dest regs
        let no ← symbolicBounded p fuel (pc+1) regs
        return .ite c x y yes no
    | some (.jump dest) => symbolicBounded p fuel dest regs

theorem symbolicBounded_correct (p : List Inst) (fuel pc : Nat) (s : Nat → Expr)
    (e : Expr) (h : symbolicBounded p fuel pc s = some e) (input : RegFile) :
    run p fuel pc (fun i => eval input (s i)) = some (eval input e) := by
  induction fuel generalizing pc s e with
  | zero => simp [symbolicBounded] at h
  | succ fuel ih =>
    cases hi : p[pc]? with
    | none => simp [symbolicBounded, hi] at h
    | some inst =>
      cases inst with
      | ret =>
        have he : s 10 = e := by simpa [symbolicBounded, hi] using h
        subst e
        simp [run, hi]
      | jump dest =>
        have hs : symbolicBounded p fuel dest s = some e := by simpa [symbolicBounded, hi] using h
        simpa [run, hi] using ih dest s e hs
      | alu op rd rs rhs =>
        have hs : symbolicBounded p fuel (pc+1) (put s rd (.op op (read s (.lit 0) rs) (operandExpr s rhs))) = some e := by
          simpa [symbolicBounded, hi] using h
        have hc := ih (pc+1) _ e hs
        rw [put_eval] at hc
        simpa only [run, hi, eval, read_eval, operand_eval] using hc
      | branch c rs rt dest =>
        cases hk : knownCmp c (read s (.lit 0#32) rs) (read s (.lit 0#32) rt) with
        | some b =>
          have hs : symbolicBounded p fuel (if b then dest else pc+1) s = some e := by
            simpa [symbolicBounded, hi, hk] using h
          have hc := knownCmp_correct c _ _ b hk input
          change cmp c (eval input (read s (.lit 0) rs)) (eval input (read s (.lit 0) rt)) = b at hc
          rw [read_eval, read_eval] at hc
          simp only [run, hi, hc]
          exact ih _ s e hs
        | none =>
          cases hy : symbolicBounded p fuel dest s with
          | none => simp [symbolicBounded, hi, hk, hy] at h
          | some yes =>
            cases hn : symbolicBounded p fuel (pc+1) s with
            | none => simp [symbolicBounded, hi, hk, hy, hn] at h
            | some no =>
              have ee : Expr.ite c (read s (.lit 0) rs) (read s (.lit 0) rt) yes no = e := by
                simpa [symbolicBounded, hi, hk, hy, hn] using h
              subst e
              simp only [run, hi, eval, read_eval]
              split
              · exact ih dest s yes hy
              · exact ih (pc+1) s no hn

def boundedCertificate (elf : List Nat) (fuel : Nat) : Option Expr := do
  let p ← decodeElf elf
  symbolicBounded p fuel 0 Expr.input

theorem certified_bounded_elf (elf : List Nat) (fuel : Nat) (e : Expr)
    (h : boundedCertificate elf fuel = some e) (regs : RegFile) :
    runElf elf fuel regs = some (eval regs e) := by
  cases hp : decodeElf elf with
  | none => simp [boundedCertificate, hp] at h
  | some p =>
    have hs : symbolicBounded p fuel 0 Expr.input = some e := by simpa [boundedCertificate, hp] using h
    have hc := symbolicBounded_correct p fuel 0 Expr.input e hs regs
    simpa [runElf, hp, eval] using hc

theorem composed_bounded_partial (sourceSem : RegFile → Option W) (cert : Expr)
    (elf : List Nat) (fuel : Nat) (antt source : Contract)
    (hc : boundedCertificate elf fuel = some cert)
    (he : ∀ regs, source.pre regs → sourceSem regs = some (eval regs cert))
    (hr : Corresponds antt source)
    (hs : ∀ regs r, source.pre regs → sourceSem regs = some r → source.post regs r)
    (regs : RegFile) (pre : antt.pre regs) :
    ∃ r, sourceSem regs = some r ∧ runElf elf fuel regs = some r ∧ antt.post regs r := by
  have hp := (hr.domain regs).mp pre
  refine ⟨eval regs cert, he regs hp, certified_bounded_elf elf fuel cert hc regs, ?_⟩
  exact (hr.result regs _).mpr (hs regs _ hp (he regs hp))

/-- Independent mathematical semantics of the exact canonical fixed-count
    Rattle loop below, with wrapping addition at every iteration. -/
def sourceLoop (n : Nat) (x y : W) : W :=
  (List.range n).foldl (fun acc i => (acc ^^^ y) + BitVec.ofNat 32 i) x

def renderLoopSource (n : Nat) : Option String := do
  guard (1 ≤ n ∧ n ≤ 32)
  return "#[total]\npub fn counter(x: u32, y: u32) -> u32 {\n    let mut acc = x;\n    for i in 0.." ++
    toString n ++ " {\n        acc = (acc ^ y).wrapping_add(i);\n    }\n    acc\n}\n"

theorem loop_source_elf_correct (n : Nat) (raw : String) (elf : List Nat)
    (cert : Expr) (fuel : Nat)
    (hr : renderLoopSource n = some raw)
    (hc : boundedCertificate elf fuel = some cert)
    (he : ∀ regs, eval regs cert = sourceLoop n (regs 10) (regs 11))
    (regs : RegFile) :
    renderLoopSource n = some raw ∧
      runElf elf fuel regs = some (sourceLoop n (regs 10) (regs 11)) := by
  refine ⟨hr, ?_⟩
  rw [certified_bounded_elf elf fuel cert hc regs, he]

#print axioms loop_source_elf_correct
#print axioms closedEval_correct
#print axioms knownCmp_correct
#print axioms symbolicBounded_correct
#print axioms certified_bounded_elf
#print axioms composed_bounded_partial
end Campaign6
