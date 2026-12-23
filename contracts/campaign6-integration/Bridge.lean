import Symbolic
import Mir

namespace Campaign6.Integration

/-- Total fragment only. Strict arithmetic and fault nodes are not erased. -/
def binOp : Campaign6.Mir.WordOp → Option Campaign6.Bin
  | .wrappingAdd => some .add
  | .wrappingSub => some .sub
  | .wrappingMul => some .mul
  | .band => some .band
  | .bor => some .bor
  | .bxor => some .xor
  | _ => none

def lowerWord (layout : Nat → Option Nat) : Campaign6.Mir.Expr 32 .word → Option Expr
  | .var n => (layout n).map Expr.input
  | .fault => none
  | .word v => some (.lit v)
  | .bin b x y => do
    return .op (← binOp b) (← lowerWord layout x) (← lowerWord layout y)

structure Pred where
  op : Campaign6.Cmp
  left : Expr
  right : Expr

def Pred.eval (r : RegFile) (p : Pred) : Bool :=
  cmp p.op (Campaign6.eval r p.left) (Campaign6.eval r p.right)

def pred (op : Campaign6.Mir.Cmp) (x y : Expr) : Pred :=
  match op with
  | .eq => ⟨.eq, x, y⟩
  | .ne => ⟨.ne, x, y⟩
  | .lt => ⟨.ltu, x, y⟩
  | .le => ⟨.geu, y, x⟩
  | .gt => ⟨.ltu, y, x⟩
  | .ge => ⟨.geu, x, y⟩

def lowerFlag (layout : Nat → Option Nat) : Campaign6.Mir.Expr 32 .flag → Option Pred
  | .var _ => none
  | .fault => none
  | .flag b => some ⟨if b then .eq else .ne, .lit 0, .lit 0⟩
  | .cmp c x y => do
    return pred c (← lowerWord layout x) (← lowerWord layout y)

def env (layout : Nat → Option Nat) (r : RegFile) : Campaign6.Mir.Env 32
  | .word, n => (layout n).map r
  | .flag, _ => none

theorem binOp_sound (b : Campaign6.Mir.WordOp) (op : Bin) (h : binOp b = some op)
    (x y : W) : Campaign6.Mir.wordOp b x y = some (bin op x y) := by
  cases b <;> simp [binOp] at h <;> subst op <;> rfl

theorem lowerWord_sound (layout : Nat → Option Nat) (e : Campaign6.Mir.Expr 32 .word)
    (s : Expr) (h : lowerWord layout e = some s) (r : RegFile) :
    e.eval (env layout r) = some (Campaign6.eval r s) := by
  cases e with
  | var n =>
    cases hn : layout n with
    | none => simp [lowerWord, hn] at h
    | some i =>
      simp [lowerWord, hn] at h
      subst s
      simp [Campaign6.Mir.Expr.eval, env, hn, Campaign6.eval]
  | fault => simp [lowerWord] at h
  | word v =>
    simp [lowerWord] at h
    subst s
    rfl
  | bin b x y =>
    cases hb : binOp b with
    | none => simp [lowerWord, hb] at h
    | some op =>
      cases hx : lowerWord layout x with
      | none => simp [lowerWord, hb, hx] at h
      | some sx =>
        cases hy : lowerWord layout y with
        | none => simp [lowerWord, hb, hx, hy] at h
        | some sy =>
          simp [lowerWord, hb, hx, hy] at h
          subst s
          simp only [Campaign6.Mir.Expr.eval, lowerWord_sound layout x sx hx r, lowerWord_sound layout y sy hy r, Campaign6.eval]
          exact binOp_sound b op hb _ _
termination_by e

theorem pred_sound (c : Campaign6.Mir.Cmp) (r : RegFile) (x y : Expr) :
    Campaign6.Mir.compareWord c (Campaign6.eval r x) (Campaign6.eval r y) = (pred c x y).eval r := by
  cases c <;> rfl

theorem lowerFlag_sound (layout : Nat → Option Nat) (e : Campaign6.Mir.Expr 32 .flag)
    (p : Pred) (h : lowerFlag layout e = some p) (r : RegFile) :
    e.eval (env layout r) = some (p.eval r) := by
  cases e with
  | var n => simp [lowerFlag] at h
  | fault => simp [lowerFlag] at h
  | flag b =>
    simp [lowerFlag] at h
    subst p
    cases b <;> rfl
  | cmp c x y =>
    cases hx : lowerWord layout x with
    | none => simp [lowerFlag, hx] at h
    | some sx =>
      cases hy : lowerWord layout y with
      | none => simp [lowerFlag, hx, hy] at h
      | some sy =>
        simp [lowerFlag, hx, hy] at h
        subst p
        simp only [Campaign6.Mir.Expr.eval, lowerWord_sound layout x sx hx r, lowerWord_sound layout y sy hy r]
        exact congrArg some (pred_sound c r sx sy)

def lowerTerm (layout : Nat → Option Nat) : Campaign6.Mir.Term 32 → Option Expr
  | .ret e => lowerWord layout e
  | .branch c a b => do
    let p ← lowerFlag layout c
    return .ite p.op p.left p.right (← lowerTerm layout a) (← lowerTerm layout b)
  | .force (t := .word) e next => do
    let _ ← lowerWord layout e
    lowerTerm layout next
  | .force (t := .flag) e next => do
    let _ ← lowerFlag layout e
    lowerTerm layout next

theorem lowerTerm_sound (layout : Nat → Option Nat) (t : Campaign6.Mir.Term 32)
    (s : Expr) (h : lowerTerm layout t = some s) (r : RegFile) :
    t.run (env layout r) = some (Campaign6.eval r s) := by
  induction t generalizing s with
  | ret e => exact lowerWord_sound layout e s h r
  | branch c a b ia ib =>
    cases hp : lowerFlag layout c with
    | none => simp [lowerTerm, hp] at h
    | some p =>
      cases ha : lowerTerm layout a with
      | none => simp [lowerTerm, hp, ha] at h
      | some sa =>
        cases hb : lowerTerm layout b with
        | none => simp [lowerTerm, hp, ha, hb] at h
        | some sb =>
          simp [lowerTerm, hp, ha, hb] at h
          subst s
          simp only [Campaign6.Mir.Term.run, lowerFlag_sound layout c p hp r, ia sa ha, ib sb hb, Campaign6.eval, Pred.eval]
          cases cmp p.op (Campaign6.eval r p.left) (Campaign6.eval r p.right) <;> rfl
  | @force ty e next ih =>
    cases ty with
    | word =>
      cases he : lowerWord layout e with
      | none => simp [lowerTerm, he] at h
      | some v =>
        simp [lowerTerm, he] at h
        simp only [Campaign6.Mir.Term.run, lowerWord_sound layout e v he r]
        exact ih s h
    | flag =>
      cases he : lowerFlag layout e with
      | none => simp [lowerTerm, he] at h
      | some v =>
        simp [lowerTerm, he] at h
        simp only [Campaign6.Mir.Term.run, lowerFlag_sound layout e v he r]
        exact ih s h

/-- A single checked theorem connects total typed MIR to accepted ELF bytes.
    Exact artifacts and correspondence of the two expressions remain explicit. -/
theorem mir_to_elf (layout : Nat → Option Nat) (code : Campaign6.Mir.Code 32)
    (src cert : Expr) (elf : List Nat) (fuel : Nat)
    (hs : lowerTerm layout (code.compile (fun _ n => .var n)) = some src)
    (hc : certificate elf fuel = some cert)
    (he : ∀ r, Campaign6.eval r cert = Campaign6.eval r src)
    (r : RegFile) :
    runElf elf fuel r = code.run (env layout r) := by
  rw [certified_elf elf fuel cert hc r, he]
  rw [← Campaign6.Mir.compile_inputs_correct code (env layout r)]
  exact (lowerTerm_sound layout _ src hs r).symm

/-- An AnTT contract proved about the MIR computation carries to the exact
    accepted leaf ELF for every valuation satisfying its precondition. -/
theorem mir_contract_to_elf (layout : Nat → Option Nat) (code : Campaign6.Mir.Code 32)
    (src cert : Expr) (elf : List Nat) (fuel : Nat) (antt source : Contract)
    (hs : lowerTerm layout (code.compile (fun _ n => .var n)) = some src)
    (hc : certificate elf fuel = some cert)
    (he : ∀ r, Campaign6.eval r cert = Campaign6.eval r src)
    (hr : Corresponds antt source)
    (spec : ∀ r v, source.pre r → code.run (env layout r) = some v → source.post r v)
    (r : RegFile) (pre : antt.pre r) :
    ∃ v, runElf elf fuel r = some v ∧ antt.post r v := by
  refine ⟨Campaign6.eval r cert, certified_elf elf fuel cert hc r, ?_⟩
  apply (hr.result r _).mpr
  apply spec r _ ((hr.domain r).mp pre)
  rw [← mir_to_elf layout code src cert elf fuel hs hc he r]
  exact certified_elf elf fuel cert hc r

#print axioms mir_contract_to_elf
#print axioms lowerTerm_sound
#print axioms mir_to_elf
end Campaign6.Integration
