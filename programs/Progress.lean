import Concurrent
namespace Embedded

-- Count successful admissions and dequeues separately from polls.
def admitted (s : Server) : Action → List Event
  | .irq e => if s.queue.length < 32 then [e] else []
  | _ => []

def taken (s : Server) : Action → List Event
  | .take => if s.active.isSome then [] else s.queue.take 1
  | _ => []

abbrev Handler := Event → Result → Result
def log (f : Handler) (label : Server → Action → List Event)
    (s : Server) : List Action → List Event
  | [] => []
  | a::xs => label s a ++ log f label (drive f s a) xs

theorem fifoStep (f : Handler) (s : Server) (a : Action) :
    taken s a ++ (drive f s a).queue = s.queue ++ admitted s a := by
  rcases s with ⟨_ | ⟨e,q⟩,_ | v,l,r⟩ <;> cases a <;>
    simp [taken,drive,admitted] <;> split <;> simp_all

theorem fifo (f : Handler) (s : Server) (xs : List Action) :
    log f taken s xs ++ (xs.foldl (drive f) s).queue = s.queue ++ log f admitted s xs := by
  induction xs generalizing s with
  | nil => simp [log]
  | cons a xs ih =>
    simp only [log,List.foldl_cons,List.append_assoc,ih]
    rw [← List.append_assoc, fifoStep,List.append_assoc]

-- The arrival joins behind exactly the items already present. Any
-- number of later arrivals, drops, and polls may intervene.
theorem boundedWait (f : Handler) (s : Server) (e : Event) (xs : List Action)
    (room : s.queue.length < 32)
    (progress : s.queue.length < (log f taken (drive f s (.irq e)) xs).length) :
    (log f taken (drive f s (.irq e)) xs)[s.queue.length]? = some e := by
  rw [← List.getElem?_append_left (l₂ := (xs.foldl (drive f) (drive f s (.irq e))).queue) progress,
      fifo]
  have eq : (drive f s (.irq e)).queue = s.queue ++ [e] := by simp [drive,room]
  rw [eq,List.append_assoc,List.getElem?_append_right (Nat.le_refl _)]
  simp

def completed (s : Server) : Action → List Event
  | .finish => s.active.toList
  | _ => []

theorem service (f : Handler) (s : Server) (xs : List Action) :
    log f completed s xs ++ (xs.foldl (drive f) s).active.toList =
      s.active.toList ++ log f taken s xs := by
  induction xs generalizing s with
  | nil => simp [log]
  | cons a xs ih =>
    have h : completed s a ++ (drive f s a).active.toList = s.active.toList ++ taken s a := by
      rcases s with ⟨_ | ⟨e,q⟩,_ | v,l,r⟩ <;> cases a <;>
        simp [completed,drive,taken] <;> split <;> simp_all
    simp only [log,List.foldl_cons,List.append_assoc,ih]
    rw [← List.append_assoc,h,List.append_assoc]

theorem byCompletion (f : Handler) (s : Server) (e : Event) (xs : List Action)
    (room : s.queue.length < 32)
    (progress : s.active.toList.length + s.queue.length <
        (log f completed (drive f s (.irq e)) xs).length) :
    (log f completed (drive f s (.irq e)) xs)[s.active.toList.length + s.queue.length]? =
      some e := by
  let u := drive f s (.irq e)
  have act : u.active = s.active := by simp [u,drive,room]
  have h := service f u xs
  rw [act] at h
  have len := congrArg List.length h
  simp only [List.length_append] at len
  change s.active.toList.length + s.queue.length < (log f completed u xs).length at progress
  rw [← List.getElem?_append_left (l₂ := (xs.foldl (drive f) u).active.toList) progress,h,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact boundedWait f s e xs room (by change s.queue.length < (log f taken u xs).length; omega)

#print axioms byCompletion
end Embedded
