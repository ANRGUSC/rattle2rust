import Compile
namespace Embedded

-- An event carries the responses supplied by its environment. A successful
-- dispatch consumes all its rows. Errors remain observable and sticky.
structure Event where
  code : Nat
  arg : Nat
  calls : Array Row

abbrev Result := Except String Machine

def dispatch (run : Cmd → M Flow) (c : Case) (e : Event) (r : Result) : Result := do
  let s ← r
  let mem := if e.code == 0 then Array.replicate 128 0 else s.mem
  let reg := #[e.code, e.arg] ++ Array.replicate (c.slots-2) 0
  let (f,t) ← run c.body {s with reg,mem,trace := e.calls,pos := 0}
  if f == .stop || t.pos != e.calls.size then throw "incomplete event"
  return {t with frames := s.frames.push t.mem}

structure Server where
  queue : List Event
  active : Option Event
  lost : Nat
  program : Result

inductive Action where
  | irq (e : Event)
  | take
  | finish
  | poll (e : Event)

-- An in-flight handler owns all program words. Arrivals may still
-- change the queue, including while that handler owns the last item.
def drive (f : Event → Result → Result) (s : Server) : Action → Server
 | .irq e => if s.queue.length < 32 then {s with queue := s.queue ++ [e]}
             else {s with lost := s.lost + 1}
 | .take => match s.active, s.queue with
    | none, e::q => {s with active := some e,queue := q}
    | _,_ => s
 | .finish => match s.active with
    | some e => {s with active := none, program := f e s.program}
    | none => s
 | .poll e => if s.active.isSome then s else {s with program := f e s.program}

-- Independent serial specification. Charge the handler at dequeue,
-- so that a prefix ending mid-handler includes its eventual result.
def flush (f : Event → Result → Result) (s : Server) : Result :=
  match s.active with
  | none => s.program
  | some e => f e s.program

def visible (s : Server) : Action → List Event
 | .take => if s.active.isSome then [] else s.queue.take 1
 | .poll e => if s.active.isSome then [] else [e]
 | _ => []

def observe (s : Server) : List Action → List Event
 | [] => []
 | a::xs => visible s a ++ observe (drive (fun _ r => r) s a) xs

theorem irrelevant (s t : Server) (h : s.queue = t.queue) (k : s.active = t.active)
    (xs : List Action) : observe s xs = observe t xs := by
  induction xs generalizing s t with
  | nil => rfl
  | cons a xs ih =>
    simp only [observe]
    congr 1
    · cases a <;> simp [visible,h,k]
    · apply ih <;> cases a <;> simp [drive,h,k] <;> split <;> simp [h,k]

theorem serial (f : Event → Result → Result) (s : Server) (xs : List Action) :
    flush f (xs.foldl (drive f) s) =
      (observe s xs).foldl (fun r e => f e r) (flush f s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons,ih,observe,List.foldl_append]
    have h : observe (drive f s a) xs = observe (drive (fun _ r => r) s a) xs := by
      apply irrelevant <;> cases a <;> simp [drive] <;> split <;> rfl
    rw [h]
    congr 1
    rcases s with ⟨_ | ⟨e,q⟩,_ | v,l,r⟩ <;> cases a <;>
      simp [visible,drive,flush] <;> (by_cases hq : q.length + 1 < 32 <;> simp [hq])

theorem scheduled (c : Case) (n : Nat) (s : Server) (xs : List Action) :
    let f := dispatch (compiled n) c
    flush f (xs.foldl (drive f) s) =
      (observe s xs).foldl (fun r e => dispatch (execute n) c e r)
        (flush (dispatch (execute n) c) s) := by
  rw [same]
  exact serial _ _ _

#print axioms scheduled
end Embedded
