import Tasks
namespace QueueBridge
open Embedded QueueModel Pipeline

/-! A finite schedule produces a concrete device transcript. The FIFO receives
a message at the reservation point; only when the consumer resumes do we
serialize its full event with that reserved payload. This is a construction
of accepted transcripts, not an assumption that a given transcript passes. -/

def packet (m : Bytes) := legal m ∧ m.length ≤ 63 ∧ m.length ≠ 0

structure Ready (s : Pipeline.State) : Prop where
  bytes : legal s.unread
  bound : s.unread.length < 2147483648
  queued : ∀ m ∈ s.queue, packet m
  reserved : ∀ m, s.held = some m → packet m

def availability (cap n : Nat) := if cap == 0 then n else min cap n

theorem availLe (cap n) : availability cap n ≤ n := by
  unfold availability
  split <;> omega

theorem payloadSize (cap n) :
    min (availability cap n &&& 255) 63 = width cap n := by
  simp [availability,lowByte,width,Nat.min_comm]

theorem widthLe (cap n) : width cap n ≤ n := by
  rw [← payloadSize,lowByte]
  exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.mod_le _ _) (availLe _ _))

theorem nextPacket (cap : Nat) (b : Bytes) (ok : legal b) (pos : 0 < width cap b.length) :
    packet (b.take (width cap b.length)) := by
  have sz : (b.take (width cap b.length)).length = width cap b.length := by
    rw [List.length_take, Nat.min_eq_left (widthLe _ _)]
  refine ⟨fun x hx => ok x (List.mem_of_mem_take hx), ?_, ?_⟩
  · rw [sz]
    exact Nat.min_le_left _ _
  · omega

theorem readyStep (cap : Nat) (s : Pipeline.State) (a : Pipeline.Action) (r : Ready s) :
    Ready (step cap s a) := by
  cases a
  · simp only [step]
    split
    · rename_i h
      refine ⟨fun x hx => r.bytes x (List.mem_of_mem_drop hx), ?_, ?_, r.reserved⟩
      · exact Nat.lt_of_le_of_lt (by simp) r.bound
      · intro m hm
        simp only [List.mem_append,List.mem_singleton] at hm
        rcases hm with hq | rfl
        · exact r.queued _ hq
        · exact nextPacket _ _ r.bytes h.2
    · exact r
  · simp only [step]
    split
    · rename_i m ms held q
      refine ⟨r.bytes,r.bound,fun x hx => r.queued x ?_, ?_⟩
      · rw [q]
        exact List.mem_cons_of_mem _ hx
      · intro x e
        simp only [Option.some.injEq] at e
        exact r.queued x (by simp [q,e])
    · exact r
  · simp only [step]
    split
    · exact r
    · exact ⟨r.bytes,r.bound,r.queued,by simp⟩

def events (cap : Nat) (s : Pipeline.State) : Pipeline.Action → List Event
  | .produce =>
    let a := availability cap s.unread.length
    let k := width cap s.unread.length
    if a &&& 255 = 0 then [waitEvent a]
    else if s.queue.length < 10 then
      [sendEvent a (10-s.queue.length) (s.unread.take k)]
    else [full a]
  | .receive => []
  | .print => s.held.toList.map recvEvent

def echo (r : Row) := if r[0]? = some 869 then r[2]? else none

def displayed (e : Event) : Option Bytes :=
  if e.code = 3 then some (e.calls.toList.filterMap echo) else none

theorem echoPuts (m : Bytes) (i : Nat) : (puts m i).filterMap echo = Pipeline.visible m := by
  unfold Pipeline.visible
  induction m generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [echo, puts, List.takeWhile, ih]

theorem displayedRecv (m : Bytes) : displayed (recvEvent m) = some (Pipeline.visible m) := by
  simp [displayed,recvEvent,echoPuts, show ∀ n, echo #[866,0,0,n] = none by intro; rfl,
    show ∀ n, echo #[867,n,0,0] = none by intro; rfl]

theorem outputs (cap : Nat) (s : Pipeline.State) (a : Pipeline.Action) :
    s.display ++ (events cap s a).filterMap displayed = (step cap s a).display := by
  cases a
  · simp only [events,step]
    split <;> split <;> try split
    all_goals simp [displayed,waitEvent,sendEvent,full]
  · simp only [events,step]
    split <;> simp
  · cases h : s.held <;> simp [events,step,h,displayedRecv]

def Accepted (e : Event) : Prop :=
  advance (compiled 96) port e blank = .ok blank

theorem acceptedStep (cap : Nat) (s : Pipeline.State) (a : Pipeline.Action) (r : Ready s) :
    ∀ e ∈ events cap s a, Accepted e := by
  cases a
  · have bound := Nat.lt_of_le_of_lt (availLe cap s.unread.length) r.bound
    simp only [events]
    split
    · rename_i idle
      simpa only [List.mem_singleton,forall_eq,Accepted] using waitOk _ bound idle
    · rename_i busy
      split
      · rename_i space
        have pos : 0 < width cap s.unread.length := by
          rw [← payloadSize]
          omega
        have legalPacket := nextPacket _ _ r.bytes pos
        simp only [List.mem_singleton,forall_eq,Accepted]
        apply sendOk _ _ _ legalPacket.1 bound busy _ (by omega) (by omega)
        rw [List.length_take,Nat.min_eq_left (widthLe _ _),payloadSize]
      · simpa only [List.mem_singleton,forall_eq,Accepted] using fullOk _ bound busy
  · simp [events]
  · cases h : s.held with
    | none => simp [events,h]
    | some m =>
      obtain ⟨ok,small,pos⟩ := r.reserved m h
      simpa [events,h,Accepted] using recvOk _ ok small pos

def history (cap : Nat) (s : Pipeline.State) : List Pipeline.Action → List Event
  | [] => []
  | a::as => events cap s a ++ history cap (step cap s a) as

theorem replayHistory (cap : Nat) (s : Pipeline.State) (as : List Pipeline.Action)
    (r : Ready s) :
    (∀ e ∈ history cap s as, Accepted e) ∧
    s.display ++ (history cap s as).filterMap displayed = (as.foldl (step cap) s).display := by
  induction as generalizing s with
  | nil => simp [history]
  | cons a as ih =>
    obtain ⟨valid,output⟩ := ih (step cap s a) (readyStep cap s a r)
    constructor
    · intro e he
      rw [history,List.mem_append] at he
      exact he.elim (acceptedStep cap s a r e) (valid e)
    · rw [history,List.filterMap_append,← List.append_assoc,outputs]
      exact output

theorem frames (es : List Event) (ok : ∀ e ∈ es, Accepted e) (s : Machine) (m : s.mem = blank) :
    ∃ t, es.foldl (fun r e => observable (compiled 96) port e r) (.ok s) = .ok t ∧
      t.mem = blank ∧ t.frames.toList = s.frames.toList ++ List.replicate es.length blank := by
  induction es generalizing s with
  | nil => exact ⟨s,rfl,m,by simp⟩
  | cons e es ih =>
    let u := {s with mem := blank, frames := s.frames.push blank}
    have step : observable (compiled 96) port e (.ok s) = .ok u := by
      have one := ok e (by simp)
      unfold Accepted at one
      unfold observable
      change (advance (compiled 96) port e s.mem >>= fun mem =>
        pure {s with mem,frames := s.frames.push mem}) = _
      rw [m,one]
      rfl
    rw [List.foldl_cons,step]
    obtain ⟨t,run,mem,fs⟩ := ih (fun e he => ok e (by simp [he])) u rfl
    exact ⟨t,run,mem,by simp [fs,u,List.replicate_succ]⟩

def transcript (cap : Nat) (b : Bytes) (as : List Pipeline.Action) :=
  history cap {unread := b} as

theorem compiledSchedules (cap : Nat) (b : Bytes) (as : List Pipeline.Action)
    (ok : legal b) (bound : b.length < 2147483648) :
    let es := transcript cap b as
    let state := Pipeline.run cap b as
    safe b state ∧ es.filterMap displayed = state.done.map Pipeline.visible ∧
      ∃ t, es.foldl (fun r e => observable (compiled 96) port e r)
          (.ok {mem := blank}) = .ok t ∧
        t.mem = blank ∧ t.frames.toList = List.replicate es.length blank := by
  have init : Ready {unread := b} := ⟨ok,bound,by simp,by simp⟩
  obtain ⟨accepted,displays⟩ := replayHistory cap _ as init
  have safeRun := allSchedules cap b as
  refine ⟨safeRun,displays.trans safeRun.2.2,?_⟩
  exact frames _ accepted {mem := blank} rfl

#print axioms compiledSchedules
end QueueBridge
