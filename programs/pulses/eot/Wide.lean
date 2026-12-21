import EOT
namespace EOT

-- Source: a driver returns a C++ bool, then the sketch negates it.
-- Rattle: the handler compares the raw result against zero.
def cppFailure (raw : Word) := !(decide (raw ≠ 0))
def portFailure (raw : Word) := decide (raw = 0)

theorem failures : cppFailure = portFailure := by
  funext raw
  by_cases h : raw = 0 <;> simp [cppFailure, portFailure, h]

def after (failed : Bool) (a : Action) (tail : List Action) : List Action :=
  match a.onZero with
  | none => tail
  | some msg => if failed then ⟨msg,none⟩ :: tail else tail

-- A world may include the entire request/reply history. A service can
-- change it even when the call never returns.
abbrev Driver (σ : Type) := σ → Request → σ × Option Word
inductive Observation
  | call (q : Request) (reply : Option Word)
  | handlerReturn (words : Array Word)

variable {σ : Type}

-- True schedules setup with a fresh handler memory. False schedules
-- the empty loop. Every completed handler exposes the entire memory.
def run (init : List Action) (failed : Word → Bool) (io : Driver σ) :
    Nat → List Action → List Bool → Array Word → σ → List Observation × σ
  | 0, _, _, _, w => ([], w)
  | _+1, [], [], mem, w => ([.handlerReturn mem], w)
  | n+1, [], boot::events, mem, w =>
    let (tail,last) := run init failed io n (if boot then init else []) events
                            (if boot then Array.replicate 128 0 else mem) w
    (.handlerReturn mem :: tail, last)
  | n+1, a::rest, events, mem, w =>
    let (next,outcome) := io w a.call
    match outcome with
    | none => ([.call a.call none], next)
    | some raw =>
      let (tail,last) := run init failed io n (after (failed raw) a rest) events mem next
      (.call a.call (some raw) :: tail, last)

theorem histories (io : Driver σ) (w : σ) (events : List Bool) (n : Nat) :
    run source cppFailure io n source events (Array.replicate 128 0) w =
    run port portFailure io n port events (Array.replicate 128 0) w := by
  rw [actions, failures]

-- The existing linked ABI exposes only abstract Boolean results and
-- void returns. This precisely identifies the quotient at the boundary.
def booleanOp (a : Action) : Bool :=
  a.onZero.isSome || a.call.1 == 970 || a.call.1 == 974

def alphabet (a : Action) := if booleanOp a then [0,1] else [0]
def normalize (a : Action) (raw : Word) : Nat :=
  if booleanOp a && !portFailure raw then 1 else 0

theorem quotient (a : Action) (tail : List Action) (raw : Word) :
    normalize a raw ∈ alphabet a ∧
    after (cppFailure raw) a tail = after (decide (normalize a raw = 0)) a tail := by
  rw [failures]
  cases a with
  | mk q opt =>
    cases opt <;> cases h : portFailure raw <;>
      simp [after, normalize, alphabet, booleanOp, h] <;> split <;> simp

structure Cut (S : Type) where
  request : Request
  replies : List Nat
  resume : Nat → S

abbrev Observe (S : Type) := S → Option (Cut S)

variable {S : Type} (f : Observe S)

def returned (c : Cut S) := c.request = (0,0,0) ∧ c.replies = [1]

-- After setup the handler accepts polls only. The empty loop must
-- actually return and re-enter the same concrete CPU state.
def stable [DecidableEq S] (s : S) : Bool :=
  match f s with
  | none => false
  | some c => decide (c.request = (0,0,0) ∧ c.replies = [1] ∧ c.resume 1 = s)

def certify [DecidableEq S] : Nat → List Action → S → Bool
  | 0, _, _ => false
  | n+1, plan, s =>
    match f s with
    | none => false
    | some c =>
      match plan with
      | [] => decide (c.request = (0,0,0) ∧ c.replies = [1]) && stable f (c.resume 1)
      | a::tail =>
        decide (c.request = a.call ∧ c.replies = alphabet a) &&
        (alphabet a).all (fun v => certify n (after (decide (v=0)) a tail) (c.resume v))

-- Consuming a reply is optional. Agreement up to the current request
-- remains meaningful if a blocking write never returns.
def Follows : Nat → List Action → S → Prop
  | 0, _, _ => True
  | n+1, [], s => ∃ c, f s = some c ∧ returned c ∧ Follows n [] (c.resume 1)
  | n+1, a::tail, s => ∃ c, f s = some c ∧ c.request = a.call ∧
      ∀ raw : Word, normalize a raw ∈ c.replies ∧
        Follows n (after (cppFailure raw) a tail) (c.resume (normalize a raw))

variable [DecidableEq S]

theorem polling (s) (h : stable f s = true) (k : Nat) : Follows f k [] s := by
  unfold stable at h
  cases e : f s with
  | none => simp [e] at h
  | some c =>
    simp [e] at h
    induction k with
    | zero => trivial
    | succ n ih => exact ⟨c,e,⟨h.1,h.2.1⟩,h.2.2.symm ▸ ih⟩

theorem sound (fuel : Nat) (plan : List Action) (s : S)
    (h : certify f fuel plan s = true) (n : Nat) : Follows f n plan s := by
  induction fuel generalizing plan s n with
  | zero => simp [certify] at h
  | succ fuel ih =>
    cases n with
    | zero => trivial
    | succ n =>
      cases e : f s with
      | none => simp [certify, e] at h
      | some c =>
        cases plan with
        | nil =>
          simp [certify,e] at h
          exact ⟨c,e,h.1,polling f _ h.2 n⟩
        | cons a tail =>
          simp [certify,e] at h
          refine ⟨c,e,h.1.1,?_⟩
          intro raw
          obtain ⟨member,eq⟩ := quotient a tail raw
          rw [h.1.2,eq]
          exact ⟨member, ih _ _ (h.2 _ member) n⟩

#print axioms failures
#print axioms histories
#print axioms quotient
#print axioms sound
end EOT

namespace EOT

-- Execute a lifted Rattle plan at the linked observation boundary.
def portObserver : Observe (List Action)
  | [] => some ⟨(0,0,0),[1],fun _ => []⟩
  | a::tail => some ⟨a.call,alphabet a,fun v => after (decide (v=0)) a tail⟩

theorem everyPrefix (n : Nat) : Follows portObserver n source port := by
  rw [actions]
  generalize port = xs
  induction n generalizing xs with
  | zero => trivial
  | succ n ih =>
    cases xs with
    | nil => exact ⟨_,rfl,⟨rfl,rfl⟩,ih []⟩
    | cons a tail =>
      refine ⟨_,rfl,rfl,?_⟩
      intro raw
      obtain ⟨mem,h⟩ := quotient a tail raw
      rw [h]
      exact ⟨mem,ih _⟩

#print axioms everyPrefix
end EOT
