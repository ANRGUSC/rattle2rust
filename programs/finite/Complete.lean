import Segments
open Lean Embedded
namespace FiniteApp

-- A finite Mealy machine extracted by running the original device fixture.
-- Rows enumerate *all* input indices for that state, including repeated events.
structure Edge where
  code : Nat
  arg : Nat
  calls : Array Row
  target : Nat
deriving FromJson, Inhabited
structure Table where
  port : Case
  width : Nat
  states : Array (Array Nat)
  rows : Array (Array Edge)
deriving FromJson

def Edge.event (e : Edge) : Event := ⟨e.code,e.arg,e.calls⟩

def edgeOK (t : Table) (i : Nat) (e : Edge) : Bool :=
  e.target < t.states.size &&
    match advance (execute 50000) t.port e.event t.states[i]! with
    | .error _ => false
    | .ok s => s == t.states[e.target]!

def complete (t : Table) : Bool :=
  t.width > 0 && t.states.size > 0 && t.states[0]! == Array.replicate 128 0 &&
  t.rows.size == t.states.size &&
  (List.range t.states.size).all (fun i =>
    t.states[i]!.size == 128 && t.rows[i]!.size == t.width &&
      (List.range t.width).all (fun a => edgeOK t i t.rows[i]![a]!))

def inputs (t : Table) (i : Nat) : List (Fin t.width) → List Event
 | [] => []
 | a::xs => let e := t.rows[i]![a.val]!
            e.event :: inputs t e.target xs

def outputs (t : Table) (i : Nat) : List (Fin t.width) → List (Array Nat)
 | [] => []
 | a::xs => let j := t.rows[i]![a.val]!.target
            t.states[j]! :: outputs t j xs

def run (port : Case) (m : Array Nat) : List Event → Except String (List (Array Nat))
 | [] => .ok []
 | x::xs => do
    let m' ← advance (compiled 50000) port x m
    return m' :: (← run port m' xs)

theorem allInputs (t : Table) (ok : complete t = true) (i : Nat)
    (valid : i < t.states.size) (xs : List (Fin t.width)) :
    run t.port t.states[i]! (inputs t i xs) = .ok (outputs t i xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    have h := ok
    simp only [complete,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
    have e := (h.2 i valid).2 a.val a.isLt
    let r := t.rows[i]![a.val]!
    change edgeOK t i r = true at e
    unfold edgeOK at e
    cases step : advance (execute 50000) t.port r.event t.states[i]! with
    | error _ => simp [step] at e
    | ok y =>
      simp [step] at e
      have one : advance (compiled 50000) t.port r.event t.states[i]! =
          .ok t.states[r.target]! := by rw [same, step, e.2]
      rw [inputs,outputs,run]
      simp only [r] at one
      rw [one]
      change (do let m ← run t.port t.states[r.target]! (inputs t r.target xs); pure (t.states[r.target]! :: m)) = _
      rw [ih r.target e.1]
      rfl

def read (s : String) : Except String Table := Json.parse s >>= fromJson?
def checked (s : String) : Bool := match read s with
  | .ok t => complete t
  | .error _ => false

theorem correspondence (s : String) (h : checked s = true) :
    ∃ t, read s = .ok t ∧ t.width > 0 ∧ ∀ xs : List (Fin t.width),
    run t.port (Array.replicate 128 0) (inputs t 0 xs) = .ok (outputs t 0 xs) := by
  unfold checked at h
  cases e : read s with
  | error _ => simp [e] at h
  | ok t =>
    simp only [e] at h
    have h' := h
    simp only [complete,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h'
    refine ⟨t,rfl,h'.1.1.1.1,?_⟩
    intro xs
    rw [← h'.1.1.2]
    exact allInputs _ h 0 h'.1.1.1.2 xs

#print axioms correspondence
end FiniteApp
