import Stateful
namespace C3

-- Model each software fade by its signed C++ loop variables. Bounds and
-- direction are a joint invariant, so subtraction on the Rust side is safe.
structure Fade where
  value : Int
  delta : Int
  direction : delta = 5 ∨ delta = -5
  range : 0 ≤ value ∧ value ≤ 255
  multiple : value % 5 = 0
  lower : value = 0 → delta = 5
  upper : value = 255 → delta = -5

def advance (x : Fade) : Fade :=
  let y := x.value + x.delta
  let d := if y ≤ 0 ∨ y ≥ 255 then -x.delta else x.delta
  ⟨y,d,by
    have := x.direction
    unfold d
    split <;> omega, by
    have := x.direction
    have := x.range
    have := x.multiple
    have := x.lower
    have := x.upper
    unfold y
    omega, by
    have := x.direction
    have := x.multiple
    unfold y
    omega, by
    have := x.range
    have := x.direction
    unfold d y
    split <;> omega, by
    have := x.range
    have := x.direction
    unfold d y
    split <;> omega⟩

def project (x : Fade) : Nat × Nat :=
  (x.value.toNat, if x.delta == 5 then 0 else 1)

def original (soft : Bool) (x : Fade) (_ : Unit) : Fade × List Nat :=
  let duty := if soft then (4095/255) * min x.value.toNat 255 else x.value.toNat
  (advance x,[duty])

def lowered (soft : Bool) (s : Nat × Nat) (_ : Unit) : (Nat × Nat) × List Nat :=
  let y := if s.2 == 0 then s.1 + 5 else s.1 - 5
  let d := if y == 0 || y >= 255 then 1-s.2 else s.2
  ((y,d),[if soft then 16*s.1 else s.1])

theorem oneFade (soft : Bool) (x : Fade) (i : Unit) :
    lowered soft (project x) i =
      (project (original soft x i).1,(original soft x i).2) := by
  obtain ⟨v,d,hd,hr,hm,hl,hu⟩ := x
  have bound : v.toNat ≤ 255 := by omega
  rcases hd with h|h <;> subst d <;>
    simp [lowered,project,original,advance,Nat.min_eq_left bound] <;>
    (repeat' first | constructor | split) <;> omega

theorem bothFades (soft : Bool) (x : Fade) (events : List Unit) :
    run (lowered soft) (project x) events =
      (project (run (original soft) x events).1,(run (original soft) x events).2) :=
  compose _ _ _ (oneFade soft) x events

def deltaSource (b : BitVec 8) (_ : Unit) := (b+1,[b.zeroExtend 32])
def deltaPort (w : BitVec 32) (_ : Unit) := ((w+1) &&& 255,[w])
def widen (b : BitVec 8) := b.zeroExtend 32

theorem deltaStep (b : BitVec 8) (i : Unit) :
    deltaPort (widen b) i = (widen (deltaSource b i).1,(deltaSource b i).2) := by
  simp [deltaPort,deltaSource,widen]
  revert b
  decide +kernel

theorem sigmaDelta (b : BitVec 8) (events : List Unit) :
    run deltaPort (widen b) events =
    (widen (run deltaSource b events).1,(run deltaSource b events).2) :=
  compose _ _ _ deltaStep b events

#print axioms bothFades
#print axioms sigmaDelta
end C3
