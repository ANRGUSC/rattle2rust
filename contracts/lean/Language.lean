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

def number (ns : Nat → Nat) (bs : Nat → Bool) : Number → Nat
  | nLit k => k
  | nRef i => ns i
  | nPlus a b => number ns bs a + number ns bs b
  | nMinus a b => number ns bs a - number ns bs b
  | nTimes a b => number ns bs a * number ns bs b
  | nDiv a b => number ns bs a / number ns bs b
  | nRem a b => number ns bs a % number ns bs b
  | nPick i a b => cond (bs i) (number ns bs a) (number ns bs b)

def flag (ns : Nat → Nat) (bs : Nat → Bool) : Flag → Bool
  | bYes => true
  | bNo => false
  | bRef i => bs i
  | bNeg a => !(flag ns bs a)
  | bSame a b => number ns bs a == number ns bs b
  | bPick t a b => cond (flag ns bs t) (flag ns bs a) (flag ns bs b)

def holds (ns : Nat → Nat) (bs : Nat → Bool) : Formula → Prop
  | pTop => True
  | pEqN a b => number ns bs a = number ns bs b
  | pEqB a b => flag ns bs a = flag ns bs b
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
  | pEqN a b => number ns bs a == number ns bs b
  | pEqB a b => flag ns bs a == flag ns bs b
  | pLt a b => decide (number ns bs a < number ns bs b)
  | pLe a b => decide (number ns bs a ≤ number ns bs b)
  | pBoth a b => accept ns bs a && accept ns bs b
  | pIff a b => accept ns bs a == accept ns bs b

theorem reflects (ns : Nat → Nat) (bs : Nat → Bool) (p : Formula) :
    accept ns bs p = true ↔ holds ns bs p := by
  induction p with
  | pIff a b h k =>
    rw [accept, holds, ← h, ← k]
    cases accept ns bs a <;> cases accept ns bs b <;> decide
  | _ => simp_all [accept, holds]
end Portable
#print axioms Portable.reflects
#print axioms Portable.normalOutcome
