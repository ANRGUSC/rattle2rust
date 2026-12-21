import Schedule
open Pipeline QueueModel

namespace QueueBridge
/-! An explicit, finite fairness bound. A round may be arbitrarily long and
may reorder, suspend or repeat actions, provided it offers every action. -/

def Fair (rounds : List (List Action)) := ∀ xs ∈ rounds, ∀ a : Action, a ∈ xs
def Quiet (cap : Nat) (s : State) :=
  s.held = none ∧ s.queue = [] ∧ width cap s.unread.length = 0

theorem quietStep (cap : Nat) (s : State) (h : Quiet cap s) (a : Action) :
    step cap s a = s := by
  obtain ⟨held,fifo,idle⟩ := h
  cases a <;> simp [step,held,fifo,idle]

theorem quietForever (cap : Nat) (s : State) (h : Quiet cap s) (xs : List Action) :
    xs.foldl (step cap) s = s := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,quietStep cap s h,ih]

theorem allStill (cap : Nat) (s : State) (h : ∀ a, step cap s a = s) : Quiet cap s := by
  have held : s.held = none := by
    have e := congrArg State.held (h .print)
    cases k : s.held <;> simp [step,k] at e ⊢
  have fifo : s.queue = [] := by
    have e := congrArg State.held (h .receive)
    cases k : s.queue <;> simp [step,k,held] at e ⊢
  refine ⟨held,fifo,?_⟩
  apply Classical.byContradiction
  intro nz
  have pos : 0 < width cap s.unread.length := by omega
  have e := congrArg State.queue (h .produce)
  simp [step,fifo,pos] at e

theorem nonincrease (cap : Nat) (s : State) (xs : List Action) :
    rank (xs.foldl (step cap) s) ≤ rank s := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    refine Nat.le_trans (ih (step cap s a)) ?_
    rcases productive cap s a with h | h
    · exact Nat.le_of_eq (congrArg rank h)
    · exact Nat.le_of_lt h

theorem progress (cap : Nat) (s : State) (xs : List Action) :
    rank (xs.foldl (step cap) s) < rank s ∨ ∀ a ∈ xs, step cap s a = s := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rcases productive cap s a with h | h
    · rw [List.foldl_cons,h]
      exact ih.imp_right (fun still b hb =>
        (List.mem_cons.mp hb).elim (fun eq => eq.symm ▸ h) (still b))
    · exact Or.inl (Nat.lt_of_le_of_lt (nonincrease cap _ xs) h)

theorem fairFinish (cap : Nat) (rounds : List (List Action)) (s : State)
    (fair : Fair rounds) (budget : rank s ≤ rounds.length) :
    Quiet cap (rounds.flatten.foldl (step cap) s) := by
  induction rounds generalizing s with
  | nil =>
    apply allStill
    intro a
    simp only [List.flatten_nil,List.foldl_nil]
    simp only [List.length_nil] at budget
    rcases productive cap s a with h | h
    · exact h
    · omega
  | cons xs rounds ih =>
    rw [List.flatten_cons,List.foldl_append]
    rcases progress cap s xs with h | h
    · apply ih _ (fun ys hy => fair ys (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons] at budget
      omega
    · have q := allStill cap s (fun a => h a (fair xs (by simp) a))
      rw [quietForever cap s q,quietForever cap s q]
      exact q

theorem finiteWindows (cap : Nat) (b : Bytes) (rounds : List (List Action))
    (pos : 0 < cap) (small : cap < 256)
    (fair : Fair rounds) (budget : 3*b.length ≤ rounds.length) :
    drained (run cap b rounds.flatten) ∧ (run cap b rounds.flatten).done.flatten = b := by
  obtain ⟨held,fifo,idle⟩ : Quiet cap (run cap b rounds.flatten) :=
    fairFinish cap rounds {unread := b} fair (by simpa [rank] using budget)
  have empty := List.length_eq_zero_iff.mp ((boundedIdle cap _ pos small).mp idle)
  exact ⟨⟨held,fifo,empty⟩,by simpa [held,fifo,empty] using
    (allSchedules cap b rounds.flatten).2.1⟩

theorem wholeBacklog (b : Bytes) (rounds : List (List Action))
    (fair : Fair rounds) (budget : 3*b.length ≤ rounds.length) :
    let s := run 0 b rounds.flatten
    s.unread = b.drop (b.length % 256) ∧ s.done.flatten = b.take (b.length % 256) := by
  obtain ⟨held,fifo,idle⟩ : Quiet 0 (run 0 b rounds.flatten) :=
    fairFinish 0 rounds {unread := b} fair (by simpa [rank] using budget)
  have rest := exactRemainder b rounds.flatten idle
  refine ⟨rest,?_⟩
  have split : (run 0 b rounds.flatten).done.flatten ++ b.drop (b.length % 256) = b := by
    simpa [held,fifo,rest] using (allSchedules 0 b rounds.flatten).2.1
  exact List.append_cancel_right (split.trans (List.take_append_drop _ _).symm)

#print axioms finiteWindows
#print axioms wholeBacklog
end QueueBridge
