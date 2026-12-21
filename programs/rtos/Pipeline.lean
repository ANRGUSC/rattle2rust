import Fifo
open QueueModel
namespace Pipeline

-- One producer, one consumer, no new input during a trial. Each send and
-- receive is atomic. Printing can be delayed while the producer runs.
structure State where
  unread : Bytes
  queue : List Bytes := []
  held : Option Bytes := none
  done : List Bytes := []
  display : List Bytes := []

inductive Action where
  | produce | receive | print

def visible (m : Bytes) := m.takeWhile fun b => b != 0

-- cap=0 exposes the entire backlog. The Arduino program assigns the
-- available count to uint8_t before it applies the 63-byte message limit.
def width (cap n : Nat) := min 63 ((if cap == 0 then n else min cap n) % 256)

def step (cap : Nat) (s : State) : Action → State
  | .produce =>
    let k := width cap s.unread.length
    if s.queue.length < 10 ∧ 0 < k then
      {s with queue := s.queue ++ [s.unread.take k], unread := s.unread.drop k}
    else s
  | .receive =>
    match s.held, s.queue with
    | none, m::ms => {s with held := some m, queue := ms}
    | _, _ => s
  | .print =>
    match s.held with
    | none => s
    | some m => {s with held := none, done := s.done ++ [m],
                         display := s.display ++ [visible m]}

def safe (initial : Bytes) (s : State) : Prop :=
  s.queue.length ≤ 10 ∧
  s.done.flatten ++ s.held.toList.flatten ++ s.queue.flatten ++ s.unread = initial ∧
  s.display = s.done.map visible

theorem preserve (input : Bytes) (s : State) (h : safe input s) (cap : Nat) (a : Action) :
    safe input (step cap s a) := by
  obtain ⟨bound, eq, out⟩ := h
  cases a
  · simp only [step]
    split
    · refine ⟨by simp; omega, ?_, out⟩
      simp [List.flatten_append,List.append_assoc] at eq ⊢
      exact eq
    · exact ⟨bound,eq,out⟩
  · simp only [step]
    split
    · rename_i m ms held q
      simp [held,q,safe,List.append_assoc] at bound eq ⊢
      exact ⟨by omega, eq, out⟩
    · exact ⟨bound,eq,out⟩
  · simp only [step]
    split
    · exact ⟨bound,eq,out⟩
    · rename_i m e
      simp [safe, e, out, List.flatten_append, List.append_assoc] at eq ⊢
      exact ⟨bound,eq⟩

def run (cap : Nat) (initial : Bytes) (xs : List Action) :=
  xs.foldl (step cap) {unread := initial}

@[elab_as_elim] theorem snoc {P : List α → Prop} (xs : List α)
    (nil : P []) (append_singleton : ∀ xs x, P xs → P (xs ++ [x])) : P xs := by
  suffices h : ∀ ys : List α, P ys.reverse by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons y ys ih => simpa using append_singleton ys.reverse y ih

theorem allSchedules (cap : Nat) (initial : Bytes) (xs : List Action) :
    safe initial (run cap initial xs) := by
  induction xs using snoc with
  | nil => simp [safe,run]
  | append_singleton xs x ih =>
    simpa [run] using preserve initial _ ih cap x

-- The quotient is invariant in unbounded-availability mode, even when the
-- receiver is suspended, the FIFO is full or a producer retry is delayed.
theorem quotient (s : State) (a : Action) :
    (step 0 s a).unread.length / 256 = s.unread.length / 256 := by
  cases a
  · simp [step,width]
    split <;> simp [List.length_drop] <;> omega
  · simp only [step]; split <;> rfl
  · simp only [step]; split <;> rfl

theorem exactRemainder (input : Bytes) (xs : List Action)
    (idle : width 0 (run 0 input xs).unread.length = 0) :
    (run 0 input xs).unread = input.drop (input.length % 256) := by
  have h : (run 0 input xs).unread.length / 256 = input.length / 256 := by
    clear idle
    induction xs using snoc with
    | nil => rfl
    | append_singleton xs x ih =>
      rw [show run 0 input (xs ++ [x]) = step 0 (run 0 input xs) x by simp [run]]
      exact (quotient _ _).trans ih
  have eq := (allSchedules 0 input xs).2.1
  let prefixBytes := (run 0 input xs).done.flatten ++
      (run 0 input xs).held.toList.flatten ++ (run 0 input xs).queue.flatten
  change prefixBytes ++ _ = input at eq
  have size := congrArg List.length eq
  rw [List.length_append] at size
  simp [width] at idle
  have len : prefixBytes.length = input.length % 256 := by omega
  rw [← len]
  simpa using congrArg (List.drop prefixBytes.length) eq

theorem stalled (input : Bytes) (h : input.length % 256 = 0) (xs : List Action) :
    run 0 input xs = {unread := input} := by
  induction xs using snoc with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [show run 0 input (xs ++ [x]) = step 0 (run 0 input xs) x by simp [run],ih]
    cases x <;> simp [step,width,h]

theorem boundedIdle (cap n : Nat) (pos : 0 < cap) (small : cap < 256) :
    width cap n = 0 ↔ n = 0 := by
  simp [width, Nat.ne_of_gt pos, Nat.mod_eq_of_lt (show min cap n < 256 by omega)] <;> omega

#print axioms allSchedules
#print axioms exactRemainder
#print axioms stalled
#print axioms boundedIdle

def rank (s : State) :=
  3*s.unread.length + 2*s.queue.length + s.held.toList.length

theorem productive (cap : Nat) (s : State) (a : Action) :
    step cap s a = s ∨ rank (step cap s a) < rank s := by
  cases a
  · simp only [step]
    split
    · right
      have le : width cap s.unread.length ≤ s.unread.length := by
        unfold width
        refine Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.mod_le _ _) ?_)
        split <;> omega
      simp [rank]
      omega
    · exact Or.inl rfl
  · simp only [step]
    split
    · rename_i m ms held q
      right
      simp [rank,q,held]
      omega
    · exact Or.inl rfl
  · simp only [step]
    split
    · exact Or.inl rfl
    · rename_i msg h
      right
      simp [rank,h]

def drained (s : State) : Prop := s.held = none ∧ s.queue = [] ∧ s.unread = []

theorem canProgress (cap : Nat) (pos : 0 < cap) (small : cap < 256) (s : State)
    (pending : ¬ drained s) : ∃ a, rank (step cap s a) < rank s := by
  cases h : s.held with
  | some m => exact ⟨.print, by simp [step,rank,h]⟩
  | none =>
    cases q : s.queue with
    | cons m ms =>
      exact ⟨.receive, by simp [step,rank,h,q]; omega⟩
    | nil =>
      have nonempty : 0 < s.unread.length := by
        simp [drained,h,q] at pending
        cases e : s.unread <;> simp_all
      have positive : 0 < width cap s.unread.length := by
        have h := boundedIdle cap s.unread.length pos small
        omega
      have ne : step cap s .produce ≠ s := by
        intro eq
        have h := congrArg State.queue eq
        simp [step,q,positive] at h
      exact ⟨.produce, (productive cap s .produce).resolve_left ne⟩

-- An enabled action always exists until the input drains under a bounded cap.
-- We do not assume that an arbitrary scheduler chooses one.
theorem drainage (cap : Nat) (pos : 0 < cap) (small : cap < 256) (s : State) :
    ∃ xs : List Action, drained (xs.foldl (step cap) s) := by
  by_cases h : drained s
  · exact ⟨[],h⟩
  · obtain ⟨a,hlt⟩ := canProgress cap pos small s h
    obtain ⟨xs,ok⟩ := drainage cap pos small (step cap s a)
    exact ⟨a::xs,ok⟩
termination_by rank s

#print axioms drainage
end Pipeline
