import Schedule
namespace QueueRing
open QueueModel Pipeline

/-! A ten-slot implementation of the Queue model. Dequeue leaves the old
bytes in place. Only the occupied interval is observable. One counter
disambiguates full and empty even when read and write indices coincide. -/

structure Ring where
  slots : Array Bytes := Array.replicate 10 []
  head : Nat := 0
  used : Nat := 0

def tail (r : Ring) := (r.head + r.used) % 10

def push (r : Ring) (m : Bytes) : Ring :=
  { r with slots := r.slots.setIfInBounds (tail r) m, used := r.used+1 }

def pop (r : Ring) : Ring :=
  { r with head := (r.head+1)%10, used := r.used-1 }

structure Represents (r : Ring) (q : List Bytes) : Prop where
  size : r.slots.size = 10
  head : r.head < 10
  used : r.used = q.length
  capacity : r.used ≤ 10
  order : ∀ i, i < q.length → r.slots[(r.head+i)%10]? = q[i]?

theorem coincident (r : Ring) (q : List Bytes) (h : Represents r q) :
    tail r = r.head ↔ r.used = 0 ∨ r.used = 10 := by
  have := h.head
  have := h.capacity
  unfold tail
  omega

theorem pushOrder (r : Ring) (q : List Bytes) (h : Represents r q)
    (free : r.used < 10) (m : Bytes) : Represents (push r m) (q ++ [m]) := by
  have count := h.used
  have start := h.head
  refine ⟨by simp [push,h.size], h.head, by simp [push,count], by simp [push]; omega, ?_⟩
  intro i hi
  simp only [List.length_append,List.length_singleton] at hi
  by_cases inOld : i < q.length
  · have distinct : (r.head+i)%10 ≠ tail r := by unfold tail; omega
    simp only [push]
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm distinct),h.order i inOld,
      List.getElem?_append_left inOld]
  · have last : i = q.length := by omega
    subst i
    have fit : tail r < r.slots.size := by rw [h.size]; exact Nat.mod_lt _ (by decide)
    simp only [push,← count]
    rw [show (r.head+r.used)%10 = tail r from rfl,Array.getElem?_setIfInBounds_self_of_lt fit]
    simp [count]

theorem first (r : Ring) (m : Bytes) (q : List Bytes) (h : Represents r (m::q)) :
    r.slots[r.head]? = some m := by
  simpa [Nat.mod_eq_of_lt h.head] using h.order 0 (by simp)

theorem popOrder (r : Ring) (m : Bytes) (q : List Bytes) (h : Represents r (m::q)) :
    Represents (pop r) q := by
  have cap := h.capacity
  refine ⟨h.size, Nat.mod_lt _ (by decide), by simp [pop,h.used], by simp [pop]; omega, ?_⟩
  intro i hi
  have e := h.order (i+1) (by simp [hi])
  have idx : ((r.head+1)%10+i)%10 = (r.head+(i+1))%10 := by omega
  simpa [pop,idx] using e

structure State where
  unread : Bytes
  fifo : Ring := {}
  held : Option Bytes := none
  done : List Bytes := []
  display : List Bytes := []

def encode (s : Pipeline.State) (r : Ring) : State :=
  ⟨s.unread,r,s.held,s.done,s.display⟩

def advance (cap : Nat) (s : State) : Action → State
  | .produce =>
    let k := width cap s.unread.length
    if s.fifo.used < 10 ∧ 0 < k then
      {s with unread := s.unread.drop k, fifo := push s.fifo (s.unread.take k)}
    else s
  | .receive =>
    match s.held with
    | some _ => s
    | none =>
      if s.fifo.used = 0 then s
      else {s with held := s.fifo.slots[s.fifo.head]?, fifo := pop s.fifo}
  | .print =>
    match s.held with
    | none => s
    | some m => {s with held := none, done := s.done ++ [m],
                         display := s.display ++ [visible m]}

def Matches (r : Ring) (s : Pipeline.State) :=
  Represents r s.queue ∧ r.head = (s.done.length + s.held.toList.length)%10

theorem simulate (cap : Nat) (s : Pipeline.State) (r : Ring) (h : Matches r s) (a : Action) :
    ∃ t, advance cap (encode s r) a = encode (step cap s a) t ∧ Matches t (step cap s a) := by
  obtain ⟨rep,offset⟩ := h
  cases a with
  | produce =>
    by_cases go : s.queue.length < 10 ∧ 0 < width cap s.unread.length
    · exact ⟨push r (s.unread.take (width cap s.unread.length)),
        by simp [advance,step,encode,rep.used,go],
        by simpa [step,go,Matches,push] using
          And.intro (pushOrder r _ rep (by rw [rep.used]; exact go.1)
            (s.unread.take (width cap s.unread.length))) offset⟩
    · exact ⟨r,by simp [advance,step,encode,rep.used,go],by simpa [step,go,Matches] using And.intro rep offset⟩
  | receive =>
    cases held : s.held with
    | some m => exact ⟨r,by simp [advance,step,encode,held],by simpa [step,held,Matches] using And.intro rep offset⟩
    | none =>
      cases q : s.queue with
      | nil => exact ⟨r,by simp [advance,step,encode,held,rep.used,q],
          by simpa [step,held,q,Matches] using And.intro rep offset⟩
      | cons m ms =>
        rw [q] at rep
        have head := first r m ms rep
        refine ⟨pop r,by simp [advance,step,encode,held,q,rep.used,head],?_⟩
        simp [step,held,q,Matches]
        refine ⟨popOrder r m ms rep,?_⟩
        simp [held] at offset
        simp [pop,offset]
  | print =>
    cases held : s.held with
    | none => exact ⟨r,by simp [advance,step,encode,held],by simpa [step,held,Matches] using And.intro rep offset⟩
    | some m =>
      refine ⟨r,by simp [advance,step,encode,held],?_⟩
      simpa [step,held,Matches] using And.intro rep offset

def physical (cap : Nat) (b : Bytes) (as : List Action) :=
  as.foldl (advance cap) {unread := b}

theorem ringSchedules (cap : Nat) (b : Bytes) (as : List Action) :
    ∃ r, physical cap b as = encode (run cap b as) r ∧ Matches r (run cap b as) := by
  induction as using Pipeline.snoc with
  | nil =>
    exact ⟨{},rfl,⟨by simp,by simp,rfl,by simp,by simp [run]⟩,rfl⟩
  | append_singleton as a ih =>
    obtain ⟨r,eq,rep⟩ := ih
    obtain ⟨t,next,ok⟩ := simulate cap _ _ rep a
    rw [show physical cap b (as ++ [a]) = advance cap (physical cap b as) a by simp [physical],
      show run cap b (as ++ [a]) = step cap (run cap b as) a by simp [run],eq]
    exact ⟨t,next,ok⟩

theorem fullRetry (cap : Nat) (s : State) (full : s.fifo.used = 10) :
    advance cap s .produce = s := by simp [advance,full]

theorem emptyRetry (cap : Nat) (s : State) (empty : s.fifo.used = 0) :
    advance cap s .receive = s := by cases h : s.held <;> simp [advance,h,empty]

theorem readWrap (r : Ring) (pos : r.head = 9) : (pop r).head = 0 := by simp [pop,pos]

theorem writeWrap (r : Ring) (m : Bytes) (pos : tail r = 9) :
    tail (push r m) = 0 := by unfold tail at *; simp only [push]; omega

-- A full queue has coincident cursors. After a receive, its old head
-- remains stale in storage until the next send overwrites that exact cell.
theorem reuseFull (r : Ring) (old incoming : Bytes) (q : List Bytes)
    (rep : Represents r (old::q)) (full : r.used = 10) :
    let next := push (pop r) incoming
    (pop r).slots[r.head]? = some old ∧
      next.slots = r.slots.setIfInBounds r.head incoming ∧
      next.used = 10 ∧ Represents next (q ++ [incoming]) := by
  have start := rep.head
  have cell : tail (pop r) = r.head := by
    simp only [tail,pop,full]
    omega
  exact ⟨first _ _ _ rep,by simp only [push,cell]; rfl,by simp [push,pop,full],
    pushOrder _ _ (popOrder _ _ _ rep) (by simp [pop,full]) incoming⟩

-- Simultaneous agreement with the checked compiled handler traces. The ring
-- is a concrete implementation of the modeled device, not an RTOS ABI claim.
theorem compiledRing (cap : Nat) (b : Bytes) (as : List Action)
    (ok : QueueBridge.legal b) (bound : b.length < 2147483648) :
    let s := physical cap b as
    let es := QueueBridge.transcript cap b as
    ∃ q : List Bytes, Represents s.fifo q ∧
      s.fifo.head = (s.done.length + s.held.toList.length)%10 ∧
      tail s.fifo = (s.done.length + s.held.toList.length + q.length)%10 ∧
      s.done.flatten ++ s.held.toList.flatten ++ q.flatten ++ s.unread = b ∧
      es.filterMap QueueBridge.displayed = s.display ∧ s.display = s.done.map visible ∧
      ∃ t, es.foldl (fun r e => Embedded.observable (Embedded.compiled 96) QueueBridge.port e r)
          (.ok {mem := QueueBridge.blank}) = .ok t ∧
        t.mem = QueueBridge.blank ∧ t.frames.toList = List.replicate es.length QueueBridge.blank := by
  obtain ⟨r,eq,rep,offset⟩ := ringSchedules cap b as
  obtain ⟨safeRun,output,frames⟩ := QueueBridge.compiledSchedules cap b as ok bound
  dsimp only
  rw [eq]
  refine ⟨(run cap b as).queue,rep,offset,?_,safeRun.2.1,output.trans safeRun.2.2.symm,
    safeRun.2.2,frames⟩
  simp [encode,tail,offset,rep.used]

def rounds (n : Nat) : List Action :=
  (List.replicate n [Action.produce,.receive,.print]).flatten

theorem repeatedRun (n b : Nat) (done display : List Bytes) :
    (rounds n).foldl (step 1) {unread := List.replicate n b, done, display} =
      {unread := [], done := done ++ List.replicate n [b],
       display := display ++ List.replicate n (visible [b])} := by
  induction n generalizing done display with
  | zero => simp [rounds]
  | succ n ih =>
    have size : width 1 (n+1) = 1 := by
      rw [width,show (if 1 == (0:Nat) then n+1 else min 1 (n+1)) = 1 by simp]
      rfl
    rw [show rounds (n+1) = [Action.produce,.receive,.print] ++ rounds n by
      simp [rounds,List.replicate_succ],List.foldl_append]
    have one : [Action.produce,.receive,.print].foldl (step 1)
        {unread := List.replicate (n+1) b,done,display} =
        {unread := List.replicate n b,done := done ++ [[b]],
         display := display ++ [visible [b]]} := by
      simp [step,size,List.replicate_succ]
    rw [one,ih]
    simp [List.replicate_succ]

-- Repeated equal messages exercise arbitrarily many wraps, including NUL.
theorem repeatedPayloads (n b : Nat) :
    let s := physical 1 (List.replicate n b) (rounds n)
    s.fifo.head = n % 10 ∧ s.fifo.used = 0 ∧ s.unread = [] ∧
      s.done = List.replicate n [b] ∧ s.display = List.replicate n (visible [b]) := by
  obtain ⟨r,eq,rep,offset⟩ := ringSchedules 1 (List.replicate n b) (rounds n)
  have empty := rep.used
  simp [run,repeatedRun] at eq offset empty
  simp [eq,encode,offset,empty]

#print axioms reuseFull
#print axioms compiledRing
#print axioms repeatedPayloads
end QueueRing
