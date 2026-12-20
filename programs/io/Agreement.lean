import Std

namespace IOProof

-- A cut is an observed device request or a handler return. The environment
-- chooses a reply or the next event by index in the displayed alphabet.
structure Request where
  code : Nat
  x : Nat
  y : Nat
  replies : List Nat
deriving DecidableEq, Repr, Inhabited

structure Stop (σ : Type) where
  request : Request
  resume : Nat → σ

abbrev Step (σ : Type) := σ → Option (Stop σ)
abbrev Pair (σ : Type) := σ × σ

variable {σ : Type}

def successors (f g : Step σ) (p : Pair σ) : Option (Request × List (Pair σ)) := do
  let a ← f p.1
  let b ← g p.2
  if a.request = b.request ∧ a.request.replies ≠ [] then
    some (a.request, a.request.replies.map fun r => (a.resume r,b.resume r))
  else none

def closed [DecidableEq σ] (f g : Step σ) (rel : List (Pair σ)) : Bool :=
  rel.all fun p => match successors f g p with
    | none => false
    | some (_,xs) => xs.all fun q => rel.any (fun t => decide (q = t))

-- Agreement requires reaching each request (no two-sided fault or timeout),
-- and continuing after *every* allowed reply, even on a nonterminating poll.
def Agree (f g : Step σ) : Nat → Pair σ → Prop
  | 0,_ => True
  | n+1,p => ∃ a b, f p.1 = some a ∧ g p.2 = some b ∧ a.request = b.request ∧
      a.request.replies ≠ [] ∧ ∀ r ∈ a.request.replies, Agree f g n (a.resume r,b.resume r)

theorem unbounded [DecidableEq σ] (f g : Step σ) (rel : List (Pair σ))
    (cert : closed f g rel = true) (n : Nat) (p : Pair σ) (hp : p ∈ rel) :
    Agree f g n p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    have h := List.all_eq_true.mp cert p hp
    cases ha : f p.1 with
    | none => simp [successors,ha] at h
    | some a =>
      cases hb : g p.2 with
      | none => simp [successors,ha,hb] at h
      | some b =>
        by_cases eq : a.request = b.request
        · by_cases empty : a.request.replies = []
          · simp [successors,ha,hb,← eq,empty,guard] at h
          · refine ⟨a,b,ha,hb,eq,empty,?_⟩
            intro r hr
            apply ih
            simp [successors,ha,hb,← eq,empty,guard] at h
            exact h r hr
        · simp [successors,ha,hb,eq,guard] at h

-- Discovery is untrusted. Only a second, independent closure check is used
-- in the proof. Running out of budget cannot produce a partial certificate.
def explore [BEq σ] [Hashable σ] (f g : Step σ) :
    Nat → List (Pair σ) → Std.HashSet (Pair σ) → Option (List (Pair σ))
  | 0,_,_ => none
  | _+1,[],seen => some seen.toList
  | k+1,p::ps,seen => do
    if seen.contains p then return ← explore f g k ps seen
    let (_,next) ← successors f g p
    explore f g k (next ++ ps) (seen.insert p)

def checked [BEq σ] [Hashable σ] [DecidableEq σ] (f g : Step σ) (start : Pair σ)
    (size : Nat) : Bool :=
  match explore f g 50000 [start] {} with
  | none => false
  | some rel => rel.length == size && (rel.any fun t => decide (start = t)) && closed f g rel

theorem certified [BEq σ] [Hashable σ] [DecidableEq σ] (f g : Step σ) (start : Pair σ)
    (size : Nat) (ok : checked f g start size = true) (n : Nat) : Agree f g n start := by
  unfold checked at ok
  split at ok
  · contradiction
  · rename_i rel _
    simp at ok
    exact unbounded f g rel ok.2 n start ok.1.2

#print axioms certified
end IOProof
