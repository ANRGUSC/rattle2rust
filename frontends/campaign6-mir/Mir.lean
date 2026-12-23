import Std

/-! A restricted model of the pinned Rattle bodies MIR.
Unsigned fixed-width scalars, scalar copies/constants, strict or wrapping
arithmetic, bitwise operators, comparisons, assignment, return and branching.
The interpreter rejects invalid/uninitialized reads and strict overflow.
No memory, calls, generics, loops, or implicit source-contract enforcement. -/

namespace Campaign6.Mir

inductive MTy where
  | word | flag
  deriving DecidableEq, Repr

abbrev Val (w : Nat) : MTy → Type
  | .word => BitVec w
  | .flag => Bool

inductive WordOp where
  | add | sub | mul | wrappingAdd | wrappingSub | wrappingMul | band | bor | bxor
  deriving DecidableEq, Repr

inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def wordOp {w : Nat} (op : WordOp) (x y : BitVec w) : Option (BitVec w) :=
  match op with
  | .add => if x.toNat + y.toNat < 2^w then some (x + y) else none
  | .sub => if y.toNat ≤ x.toNat then some (x - y) else none
  | .mul => if x.toNat * y.toNat < 2^w then some (x * y) else none
  | .wrappingAdd => some (x + y)
  | .wrappingSub => some (x - y)
  | .wrappingMul => some (x * y)
  | .band => some (x &&& y)
  | .bor => some (x ||| y)
  | .bxor => some (x ^^^ y)

def compareWord {w : Nat} (op : Cmp) (x y : BitVec w) : Bool :=
  match op with
  | .eq => x == y
  | .ne => !(x == y)
  | .lt => decide (x.toNat < y.toNat)
  | .le => decide (x.toNat ≤ y.toNat)
  | .gt => decide (y.toNat < x.toNat)
  | .ge => decide (y.toNat ≤ x.toNat)

inductive Expr (w : Nat) : MTy → Type where
  | var {t : MTy} : Nat → Expr w t
  | fault {t : MTy} : Expr w t
  | word : BitVec w → Expr w .word
  | flag : Bool → Expr w .flag
  | bin : WordOp → Expr w .word → Expr w .word → Expr w .word
  | cmp : Cmp → Expr w .word → Expr w .word → Expr w .flag

abbrev Env (w : Nat) := (t : MTy) → Nat → Option (Val w t)
abbrev Sub (w : Nat) := (t : MTy) → Nat → Expr w t

def Expr.eval {w : Nat} (ρ : Env w) {t : MTy} : Expr w t → Option (Val w t)
  | .var n => ρ t n
  | .fault => none
  | .word x => some x
  | .flag b => some b
  | .bin op a b => do wordOp op (← a.eval ρ) (← b.eval ρ)
  | .cmp op a b => do pure (compareWord op (← a.eval ρ) (← b.eval ρ))

def Expr.subst {w : Nat} (σ : Sub w) {t : MTy} : Expr w t → Expr w t
  | .var n => σ t n
  | .fault => .fault
  | .word x => .word x
  | .flag b => .flag b
  | .bin op a b => .bin op (a.subst σ) (b.subst σ)
  | .cmp op a b => .cmp op (a.subst σ) (b.subst σ)

theorem Expr.eval_subst {w : Nat} (σ : Sub w) (ρ τ : Env w)
    (h : ∀ t n, (σ t n).eval ρ = τ t n) {t : MTy} (e : Expr w t) :
    (e.subst σ).eval ρ = e.eval τ := by
  induction e with
  | var n => exact h _ n
  | fault | word | flag => rfl
  | bin _ _ _ ha hb | cmp _ _ _ ha hb => simp only [Expr.subst, Expr.eval, ha, hb] <;> rfl

def update {F : MTy → Type} (m : (t : MTy) → Nat → F t) (s : MTy)
    (dst : Nat) (v : F s) : (t : MTy) → Nat → F t :=
  fun t n => if h : t = s then
    if n = dst then h.symm ▸ v else m t n
  else m t n

inductive Code (w : Nat) : Type where
  | assign {t : MTy} : Nat → Expr w t → Code w → Code w
  | branch : Expr w .flag → Code w → Code w → Code w
  | ret : Expr w .word → Code w

def Code.run {w : Nat} (env : Env w) : Code w → Option (BitVec w)
  | .assign (t := t) dst e next => do
    let v ← e.eval env
    next.run (update env t dst (some v))
  | .branch c yes no => do
    let b ← c.eval env
    if b = true then yes.run env else no.run env
  | .ret e => e.eval env

/-- A symbolic computation with no mutable locations. A force node prevents
elimination of a dead strict-overflowing assignment. Expressions refer only to
the immutable incoming argument environment. -/
inductive Term (w : Nat) : Type where
  | force {t : MTy} : Expr w t → Term w → Term w
  | branch : Expr w .flag → Term w → Term w → Term w
  | ret : Expr w .word → Term w

def Term.run {w : Nat} (inputs : Env w) : Term w → Option (BitVec w)
  | .force e next => do
    let _ ← e.eval inputs
    next.run inputs
  | .branch c yes no => do
    let b ← c.eval inputs
    if b = true then yes.run inputs else no.run inputs
  | .ret e => e.eval inputs

def Code.compile {w : Nat} (σ : Sub w) : Code w → Term w
  | .assign (t := t) dst e next =>
    let e' := e.subst σ
    .force e' (next.compile (update σ t dst e'))
  | .branch c yes no => .branch (c.subst σ) (yes.compile σ) (no.compile σ)
  | .ret e => .ret (e.subst σ)

/-- Reusable all-input simulation for symbolic normalization, including faults
and arbitrary branch depth; no bounded search or bit-blast needed. -/
theorem compile_correct {w : Nat} (c : Code w) (σ : Sub w) (ρ τ : Env w)
    (h : ∀ t n, (σ t n).eval ρ = τ t n) :
    (c.compile σ).run ρ = c.run τ := by
  induction c generalizing σ τ with
  | @assign t dst e next ih =>
    simp only [Code.compile, Term.run, Code.run, Expr.eval_subst σ ρ τ h e]
    cases hv : e.eval τ with
    | none => rfl
    | some v =>
      change (Code.compile (update σ t dst (e.subst σ)) next).run ρ = next.run (update τ t dst (some v))
      apply ih
      intro s n
      cases s <;> cases t <;> by_cases hn : n = dst <;>
        simp [update, hn, h, Expr.eval_subst σ ρ τ h e, hv]
  | branch cond yes no hy hn =>
    simp only [Code.compile, Term.run, Code.run, Expr.eval_subst σ ρ τ h cond]
    cases cond.eval τ with
    | none => rfl
    | some v =>
      cases v <;> simp [hy σ τ h, hn σ τ h]
  | ret e => exact Expr.eval_subst σ ρ τ h e

/-- The identity substitution is the compilation boundary for input locals. -/
theorem compile_inputs_correct {w : Nat} (c : Code w) (ρ : Env w) :
    (c.compile (fun _ n => .var n)).run ρ = c.run ρ :=
  compile_correct c (fun _ n => .var n) ρ ρ (by intros; rfl)

/-- Parameter slots (0 through length-1) begin initialized, all other
word slots and all flag slots begin uninitialized. -/
def inputs {w : Nat} (args : List (BitVec w)) : Env w
  | .word, n => args[n]?
  | .flag, _ => none

#print axioms compile_inputs_correct
end Campaign6.Mir
