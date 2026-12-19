import Concurrent
open Lean
namespace Embedded

-- Each observation includes *all* 128 before/after words. The event
-- includes device arguments and replies, so a mismatched call is an error.
structure Segment where
  pre : Array Nat
  post : Array Nat
  code : Nat
  arg : Nat
  calls : Array Row
deriving FromJson

def Segment.input (e : Segment) : Event := ⟨e.code,e.arg,e.calls⟩

structure Bank where
  scenario : Case
  segments : List Segment
deriving FromJson

def advance (run : Cmd → M Flow) (c : Case) (e : Event) (mem : Array Nat) :
    Except String (Array Nat) := do
  let t ← dispatch run c e (.ok {mem})
  return t.mem

def validSegment (c : Case) (e : Segment) : Bool :=
  e.pre.size == 128 && e.post.size == 128 &&
    match advance (execute 50000) c e.input e.pre with
    | .error _ => false
    | .ok mem => mem == e.post

def validBank (b : Bank) : Bool :=
  !b.segments.isEmpty && b.segments.all (validSegment b.scenario)

inductive Path (b : Bank) : Array Nat → List Event → List (Array Nat) → Prop
 | empty (m) : Path b m [] []
 | step (e : Segment) {xs ys} : e ∈ b.segments → Path b e.post xs ys →
     Path b e.pre (e.input :: xs) (e.post :: ys)

def observable (run : Cmd → M Flow) (c : Case) (e : Event) (r : Result) : Result := do
  let s ← r
  let mem ← advance run c e s.mem
  return {s with mem, frames := s.frames.push mem}

theorem splice (b : Bank) (ok : validBank b = true) (s : Machine) {xs ys}
    (p : Path b s.mem xs ys) :
    ∃ t, xs.foldl (fun r e => observable (compiled 50000) b.scenario e r) (.ok s) =
      .ok t ∧ t.frames.toList = s.frames.toList ++ ys := by
  generalize h : s.mem = m at p
  induction p generalizing s with
  | empty => exact ⟨s,rfl,by simp⟩
  | step e member _ ih =>
    simp only [validBank, Bool.and_eq_true,List.all_eq_true] at ok
    have v := ok.2 e member
    have one : advance (compiled 50000) b.scenario e.input s.mem = .ok e.post := by
      rw [same,h]
      unfold validSegment at v
      cases k : advance (execute 50000) b.scenario e.input e.pre <;> simp [k] at v ⊢
      exact v.2
    let u := {s with mem := e.post, frames := s.frames.push e.post}
    have a : observable (compiled 50000) b.scenario e.input (.ok s) = .ok u := by
      unfold observable
      change (advance (compiled 50000) b.scenario e.input s.mem >>= fun mem => pure {s with mem,frames := s.frames.push mem}) = _
      rw [one]
      rfl
    rw [List.foldl_cons,a]
    obtain ⟨t,r,w⟩ := ih u rfl
    exact ⟨t,r,by simp [w,u]⟩

def Composes (b : Bank) : Prop :=
  ∀ (s : Machine) (xs : List Action) (ys : List (Array Nat)),
    let start : Server := ⟨[],none,0,.ok s⟩
    let f := observable (compiled 50000) b.scenario
    Path b s.mem (observe start xs) ys →
      ∃ t, flush f (xs.foldl (drive f) start) = .ok t ∧
        t.frames.toList = s.frames.toList ++ ys

theorem concurrentPaths (b : Bank) (ok : validBank b = true) : Composes b := by
  intro s xs ys start f path
  rw [serial]
  exact splice b ok s path

def readBank (text : String) : Except String Bank := Json.parse text >>= fromJson?
def certifyBank (text : String) : Bool :=
  match readBank text with
  | .ok b => validBank b
  | _ => false

theorem bankSound (text : String) (h : certifyBank text = true) :
    ∃ b, readBank text = .ok b ∧ Composes b := by
  unfold certifyBank at h
  cases e : readBank text with
  | error => simp [e] at h
  | ok b =>
    simp [e] at h
    exact ⟨b,rfl,concurrentPaths b h⟩
#print axioms bankSound
end Embedded
