import Schedule
namespace QueueBridge
open Embedded QueueModel

/-! A separate 32-entry callback server drives the ten-message application.
A rejected IRQ increments the server's loss counter. The source retains
that event for the next offer. Dequeue charges a handler even if this finite
prefix ends before it releases the slot. -/
inductive Tick where
  | offer | take | finish

abbrev Service := Event → Result → Result

def weave (f : Service) : List Tick → Server → List Event → List Action
  | [], _, _ => []
  | .offer::ts, s, [] => weave f ts s []
  | .offer::ts, s, e::es =>
      .irq e :: weave f ts (drive f s (.irq e)) (if s.queue.length < 32 then es else e::es)
  | .take::ts, s, es => .take :: weave f ts (drive f s .take) es
  | .finish::ts, s, es => .finish :: weave f ts (drive f s .finish) es

def offers : List Action → Nat
  | [] => 0
  | .irq _::xs => offers xs + 1
  | _::xs => offers xs

theorem traceCons (f : Service) (s : Server) (a : Action) (xs : List Action) :
    observe s (a::xs) = visible s a ++ observe (drive f s a) xs := by
  rw [observe]
  congr 1
  apply irrelevant <;> cases a <;> simp [drive] <;> split <;> rfl

theorem takeCharge (f : Service) (s : Server) :
    visible s .take ++ (drive f s .take).queue = s.queue ∧
      (drive f s .take).queue.length ≤ s.queue.length ∧ (drive f s .take).lost = s.lost := by
  cases a : s.active <;> cases e : s.queue <;> simp [visible,drive,a,e]

theorem finishCharge (f : Service) (s : Server) :
    (drive f s .finish).queue = s.queue ∧ (drive f s .finish).lost = s.lost := by
  cases a : s.active <;> simp [drive,a]

theorem inOrder (f : Service) (ts : List Tick) (s : Server) (es : List Event)
    (bound : s.queue.length ≤ 32) :
    let xs := weave f ts s es
    let t := xs.foldl (drive f) s
    ∃ pending, observe s xs ++ t.queue ++ pending = s.queue ++ es ∧
      t.queue.length ≤ 32 ∧ t.lost + es.length = s.lost + offers xs + pending.length := by
  induction ts generalizing s es with
  | nil => exact ⟨es, rfl,bound,by simp [weave,offers]⟩
  | cons a ts ih =>
    cases a with
    | take =>
      obtain ⟨charge,le,lost⟩ := takeCharge f s
      obtain ⟨pending,eq,b,h⟩ := ih _ es (Nat.le_trans le bound)
      refine ⟨pending,?_,b,?_⟩
      · simp only [weave,traceCons f,List.foldl_cons,List.append_assoc]
        rw [List.append_assoc] at eq
        rw [eq,← List.append_assoc,charge]
      · simpa only [weave,offers,List.foldl_cons,lost] using h
    | finish =>
      obtain ⟨q,lost⟩ := finishCharge f s
      obtain ⟨pending,eq,b,h⟩ := ih (drive f s .finish) es (by rw [q]; exact bound)
      refine ⟨pending,?_,b,?_⟩
      · simpa only [weave,traceCons f,List.foldl_cons,visible,List.nil_append,q] using eq
      · simpa only [weave,offers,List.foldl_cons,lost] using h
    | offer =>
      cases es with
      | nil => exact ih s [] bound
      | cons e es =>
        by_cases free : s.queue.length < 32
        · obtain ⟨pending,eq,b,h⟩ := ih (drive f s (.irq e)) es (by simp [drive,free]; omega)
          simp only [weave,free,ite_true,List.foldl_cons,traceCons f,visible,List.nil_append,offers]
          refine ⟨pending,?_,b,?_⟩
          · simpa [drive,free,List.append_assoc] using eq
          · simp only [drive,free,ite_true,List.length_cons] at h ⊢
            omega
        · obtain ⟨pending,eq,b,h⟩ := ih (drive f s (.irq e)) (e::es)
            (by simpa [drive,free] using bound)
          simp only [weave,free,ite_false,List.foldl_cons,traceCons f,visible,List.nil_append,offers]
          refine ⟨pending,?_,b,?_⟩
          · simpa [drive,free] using eq
          · simp only [drive,free,ite_false,List.length_cons] at h ⊢
            omega

def callbackService := observable (compiled 96) port
def initialServer : Server := ⟨[],none,0,.ok {mem := blank}⟩

theorem callbackSchedules (cap : Nat) (b : Bytes) (as : List Pipeline.Action) (ts : List Tick)
    (ok : legal b) (bound : b.length < 2147483648) :
    let es := transcript cap b as
    let xs := weave callbackService ts initialServer es
    let t := xs.foldl (drive callbackService) initialServer
    let seen := observe initialServer xs
    ∃ pending m, seen ++ t.queue ++ pending = es ∧ t.queue.length ≤ 32 ∧
      t.lost + es.length = offers xs + pending.length ∧
      flush callbackService t = .ok m ∧ m.mem = blank ∧
      m.frames.toList = List.replicate seen.length blank ∧
      seen.filterMap displayed ++ (t.queue ++ pending).filterMap displayed =
        (Pipeline.run cap b as).done.map Pipeline.visible := by
  intro es xs t seen
  obtain ⟨pending,order,le,count⟩ := inOrder callbackService ts initialServer es (by decide)
  change seen ++ t.queue ++ pending = es at order
  have init : Ready {unread := b} := ⟨ok,bound,by simp,by simp⟩
  obtain ⟨accepted,out⟩ := replayHistory cap _ as init
  have covered : ∀ e ∈ seen, Accepted e := by
    intro e he
    apply accepted
    change e ∈ es
    rw [← order]
    simp [he]
  obtain ⟨m,replay,mem,fs⟩ := frames seen covered {mem := blank} rfl
  refine ⟨pending,m,order,le,?_,?_,mem,fs,?_⟩
  · exact count.trans (by change 0 + offers xs + pending.length = _; simp)
  · unfold t
    rw [serial]
    exact replay
  · rw [← List.filterMap_append,← List.append_assoc,order]
    exact out.trans (Pipeline.allSchedules cap b as).2.2

#print axioms callbackSchedules
end QueueBridge
