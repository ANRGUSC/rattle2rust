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
