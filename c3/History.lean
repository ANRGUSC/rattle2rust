import Stateful
namespace C3

-- Observe only events the task can see. An arrival by itself is not an
-- update to the task-owned program. Events can wait behind a poll.
def visible (s : Reference) : Action → List Input
  | .interrupt _ => []
  | .consume => match s.queue with
    | [] => []
    | v::_ => [.edge v]
  | .check => [.poll]

def history (s : Reference) : List Action → List Input
  | [] => []
  | a::xs => visible s a ++ history (refStep s a).1 xs

def incoming : List Action → Nat
  | [] => 0
  | .interrupt _ :: xs => incoming xs + 1
  | _ :: xs => incoming xs

def edges : List Input → Nat
  | [] => 0
  | .edge _ :: xs => edges xs + 1
  | .poll :: xs => edges xs

theorem account (s : Reference) (xs : List Action) :
    s.queue.length + s.drops + incoming xs =
      edges (history s xs) + (run refStep s xs).1.queue.length +
      (run refStep s xs).1.drops := by
  induction xs generalizing s with
  | nil => simp [incoming,history,edges,run]
  | cons a xs ih =>
    have h := ih (refStep s a).1
    cases a with
    | check =>
      simp [history,visible,incoming,edges,run,refStep] at *
      exact h
    | interrupt v =>
      by_cases b : s.queue.length < 32 <;>
        simp [history,visible,incoming,run,refStep,b] at h ⊢ <;> omega
    | consume =>
      cases eq : s.queue <;>
        simp [history,visible,incoming,edges,run,refStep,eq] at h ⊢ <;> omega

theorem serialized (s : Reference) (xs : List Action) :
    run sketch s.program (history s xs) =
      ((run refStep s xs).1.program, (run refStep s xs).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (refStep s a).1
    cases a with
    | check =>
      simp only [history,visible,List.singleton_append,run,refStep] at h ⊢
      rw [h]
    | interrupt v =>
      by_cases b : s.queue.length < 32 <;>
        simp [history,visible,run,refStep,b] at h ⊢ <;> exact h
    | consume =>
      cases eq : s.queue with
      | nil => simpa [history,visible,run,refStep,eq] using h
      | cons v vs =>
        simp [history,visible,run,refStep,eq] at h ⊢
        simp only [h, and_self]

theorem reports (xs : List Action) :
    (run hw initial xs).2 = (run sketch {} (history empty xs)).2 := by
  rw [(fromBoot xs).2]
  have h := congrArg Prod.snd (serialized empty xs)
  exact h.symm

-- The original sketch's checkPressed tests a flag, prints the counter,
-- then clears the flag. A new edge can arrive between print and clear.
def splitCheck (k : Key) : Key × Reports :=
  ({hit k with pending := false}, report 16 k)

def serialFirst (k : Key) : Key × Reports :=
  (hit {k with pending := false},report 16 k)

def serialLast (k : Key) : Key × Reports :=
  ({hit k with pending := false},report 16 (hit k))

theorem nonAtomic :
    let k : Key := ⟨1,true⟩
    splitCheck k ≠ serialFirst k ∧ splitCheck k ≠ serialLast k := by
  decide +kernel

#print axioms reports
#print axioms account
#print axioms nonAtomic
end C3
