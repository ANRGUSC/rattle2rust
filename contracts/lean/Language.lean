-- Constructor names and arities are shared verbatim with Language.antt.
namespace Portable
inductive Number where
  | nLit (k : Nat)
  | nRef (i : Nat)
  | nPlus (a b : Number)
  | nMinus (a b : Number)
  | nTimes (a b : Number)
  | nDiv (a b : Number)
  | nRem (a b : Number)
  | nPick (i : Nat) (a b : Number)
open Number

inductive Flag where
  | bYes
  | bNo
  | bRef (i : Nat)
  | bNeg (a : Flag)
  | bSame (a b : Number)
  | bPick (test a b : Flag)
open Flag

inductive Formula where
  | pTop
  | pEqN (a b : Number)
  | pEqB (a b : Flag)
  | pLt (a b : Number)
  | pLe (a b : Number)
  | pBoth (a b : Formula)
  | pIff (a b : Formula)
open Formula

-- The computational equations below match the AnTT equations literally.
abbrev eqb (x y : Nat) : Bool := x == y
abbrev beq (x y : Bool) : Bool := x == y
abbrev ltb (x y : Nat) : Bool := decide (x < y)
abbrev leb (x y : Nat) : Bool := decide (x ≤ y)
abbrev not (b : Bool) : Bool := !b

def number (ns : Nat → Nat) (bs : Nat → Bool) : Number → Nat
  | nLit k => k
  | nRef i => ns i
  | nPlus a b => number ns bs a + number ns bs b
  | nMinus a b => number ns bs a - number ns bs b
  | nTimes a b => number ns bs a * number ns bs b
  | nDiv a b => number ns bs a / number ns bs b
  | nRem a b => number ns bs a % number ns bs b
  | nPick i a b => cond (bs i) (number ns bs a) (number ns bs b)

def flagValue (ns : Nat → Nat) (bs : Nat → Bool) : Flag → Bool
  | bYes => true
  | bNo => false
  | bRef i => bs i
  | bNeg a => not (flagValue ns bs a)
  | bSame a b => eqb (number ns bs a) (number ns bs b)
  | bPick t a b => cond (flagValue ns bs t) (flagValue ns bs a) (flagValue ns bs b)

def holds (ns : Nat → Nat) (bs : Nat → Bool) : Formula → Prop
  | pTop => True
  | pEqN a b => number ns bs a = number ns bs b
  | pEqB a b => flagValue ns bs a = flagValue ns bs b
  | pLt a b => number ns bs a < number ns bs b
  | pLe a b => number ns bs a ≤ number ns bs b
  | pBoth a b => holds ns bs a ∧ holds ns bs b
  | pIff a b => holds ns bs a ↔ holds ns bs b

inductive Mode where
  | partialRun
  | noPanic
  | totalRun

-- An obligation on a single observation, without a memory or scheduler model.
def outcome (m : Mode) (returned panicked : Prop) (post : Prop) : Prop :=
  match m with
  | .partialRun => returned → post
  | .noPanic => ¬panicked ∧ (returned → post)
  | .totalRun => returned ∧ ¬panicked ∧ post

theorem normalOutcome (m : Mode) (post : Prop) : outcome m True False post ↔ post := by
  cases m <;> simp [outcome]
end Portable
open Portable Portable.Number Portable.Flag Portable.Formula

namespace Portable
def accept (ns : Nat → Nat) (bs : Nat → Bool) : Formula → Bool
  | pTop => true
  | pEqN a b => eqb (number ns bs a) (number ns bs b)
  | pEqB a b => beq (flagValue ns bs a) (flagValue ns bs b)
  | pLt a b => ltb (number ns bs a) (number ns bs b)
  | pLe a b => leb (number ns bs a) (number ns bs b)
  | pBoth a b => accept ns bs a && accept ns bs b
  | pIff a b => beq (accept ns bs a) (accept ns bs b)

theorem reflects (ns : Nat → Nat) (bs : Nat → Bool) (p : Formula) :
    accept ns bs p = true ↔ holds ns bs p := by
  induction p with
  | pIff a b h k =>
    rw [accept, holds, ← h, ← k]
    cases accept ns bs a <;> cases accept ns bs b <;> decide
  | _ => simp_all [accept, holds, beq, eqb, ltb, leb]
end Portable
#print axioms Portable.reflects
#print axioms Portable.normalOutcome

namespace Portable
theorem flagDomain (n : Nat) : n < 2 ↔ ∃ b : Bool, b.toNat = n := by
  constructor
  · intro h
    have h' : n = 0 ∨ n = 1 := by omega
    rcases h' with h'|h'
    · exact ⟨false, h'.symm⟩
    · exact ⟨true, h'.symm⟩
  · rintro ⟨b,rfl⟩
    cases b <;> decide

theorem flagRoundTrip (b : Bool) : decide (b.toNat = 1) = b := by
  cases b <;> rfl
end Portable
#print axioms Portable.flagDomain
#print axioms Portable.flagRoundTrip

namespace Portable
/-- The only semantic assumptions for transporting the Boolean decision to a
second representation. No field mentions a formula or a whole contract. -/
structure ScalarModel where
  N : Type
  B : Type
  nat : Nat → N
  bit : Bool → B
  (plus minus times divide rem : N → N → N)
  (eq lt le : N → N → B)
  neg : B → B
  (same both : B → B → B)
  chooseN : B → N → N → N
  chooseB : B → B → B → B
  faithful : ∀ x y, bit x = bit y → x = y
  plus_ok : ∀ x y, plus (nat x) (nat y) = nat (x + y)
  minus_ok : ∀ x y, minus (nat x) (nat y) = nat (x - y)
  times_ok : ∀ x y, times (nat x) (nat y) = nat (x * y)
  divide_ok : ∀ x y, divide (nat x) (nat y) = nat (x / y)
  rem_ok : ∀ x y, rem (nat x) (nat y) = nat (x % y)
  eq_ok : ∀ x y, eq (nat x) (nat y) = bit (eqb x y)
  lt_ok : ∀ x y, lt (nat x) (nat y) = bit (ltb x y)
  le_ok : ∀ x y, le (nat x) (nat y) = bit (leb x y)
  neg_ok : ∀ x, neg (bit x) = bit (not x)
  same_ok : ∀ x y, same (bit x) (bit y) = bit (beq x y)
  both_ok : ∀ x y, both (bit x) (bit y) = bit (x && y)
  chooseN_ok : ∀ t x y, chooseN (bit t) (nat x) (nat y) = nat (cond t x y)
  chooseB_ok : ∀ t x y, chooseB (bit t) (bit x) (bit y) = bit (cond t x y)

namespace ScalarModel
-- A witness that the primitive laws are simultaneously satisfiable.
def standard : ScalarModel where
  N := Nat
  B := Bool
  nat := id
  bit := id
  plus := Nat.add
  minus := Nat.sub
  times := Nat.mul
  divide := Nat.div
  rem := Nat.mod
  eq := eqb
  lt := ltb
  le := leb
  neg := Portable.not
  same := beq
  both := Bool.and
  chooseN := cond
  chooseB := cond
  faithful := fun _ _ h => h
  plus_ok := fun _ _ => rfl
  minus_ok := fun _ _ => rfl
  times_ok := fun _ _ => rfl
  divide_ok := fun _ _ => rfl
  rem_ok := fun _ _ => rfl
  eq_ok := fun _ _ => rfl
  lt_ok := fun _ _ => rfl
  le_ok := fun _ _ => rfl
  neg_ok := fun _ => rfl
  same_ok := fun _ _ => rfl
  both_ok := fun _ _ => rfl
  chooseN_ok := fun _ _ _ => rfl
  chooseB_ok := fun _ _ _ => rfl

variable (m : ScalarModel) (ns : Nat → Nat) (bs : Nat → Bool)

def num : Number → m.N
  | nLit k => m.nat k
  | nRef i => m.nat (ns i)
  | nPlus a b => m.plus (num a) (num b)
  | nMinus a b => m.minus (num a) (num b)
  | nTimes a b => m.times (num a) (num b)
  | nDiv a b => m.divide (num a) (num b)
  | nRem a b => m.rem (num a) (num b)
  | nPick i a b => m.chooseN (m.bit (bs i)) (num a) (num b)

def flag : Flag → m.B
  | bYes => m.bit true
  | bNo => m.bit false
  | bRef i => m.bit (bs i)
  | bNeg a => m.neg (flag a)
  | bSame a b => m.eq (m.num ns bs a) (m.num ns bs b)
  | bPick t a b => m.chooseB (flag t) (flag a) (flag b)

def run : Formula → m.B
  | pTop => m.bit true
  | pEqN a b => m.eq (m.num ns bs a) (m.num ns bs b)
  | pEqB a b => m.same (m.flag ns bs a) (m.flag ns bs b)
  | pLt a b => m.lt (m.num ns bs a) (m.num ns bs b)
  | pLe a b => m.le (m.num ns bs a) (m.num ns bs b)
  | pBoth a b => m.both (run a) (run b)
  | pIff a b => m.same (run a) (run b)

theorem num_commutes (a : Number) : m.num ns bs a = m.nat (number ns bs a) := by
  induction a <;> simp_all [num, number, m.plus_ok, m.minus_ok, m.times_ok,
    m.divide_ok, m.rem_ok, m.chooseN_ok]

theorem flag_commutes (a : Flag) : m.flag ns bs a = m.bit (flagValue ns bs a) := by
  induction a <;> simp_all [flag, flagValue, num_commutes, m.eq_ok, m.neg_ok, m.chooseB_ok]

theorem commutes (p : Formula) : m.run ns bs p = m.bit (accept ns bs p) := by
  induction p <;> simp_all [run, accept, num_commutes, flag_commutes, m.eq_ok, m.lt_ok,
    m.le_ok, m.same_ok, m.both_ok]

theorem transport (p : Formula) : m.run ns bs p = m.bit true ↔ accept ns bs p = true := by
  rw [commutes]
  exact ⟨m.faithful _ _, congrArg m.bit⟩
end ScalarModel
end Portable
#print axioms Portable.ScalarModel.standard
#print axioms Portable.ScalarModel.transport
