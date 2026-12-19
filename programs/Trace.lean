import Compile
open Lean
namespace Embedded

structure Witness where
  scenario : Case
  frames : Array (Array Nat)
deriving FromJson

def readWitness (s : String) : Except String Witness := Json.parse s >>= fromJson?

def checkTrace (text : String) : Bool :=
  match readWitness text with
  | .error _ => false
  | .ok w =>
    match replay w.scenario (execute 50000) with
    | .error _ => false
    | .ok s => !w.frames.isEmpty && s.frames == w.frames && s.pos == w.scenario.trace.size

def Matches (text : String) : Prop :=
  ∃ w s, readWitness text = .ok w ∧ replay w.scenario (compiled 50000) = .ok s ∧
    s.frames = w.frames ∧ s.pos = w.scenario.trace.size ∧ w.frames ≠ #[]

theorem checkedTrace (text : String) (h : checkTrace text = true) : Matches text := by
  unfold checkTrace at h
  cases e : readWitness text with
  | error => simp [e] at h
  | ok w =>
    cases r : replay w.scenario (execute 50000) with
    | error => simp [e,r] at h
    | ok s =>
      simp [e,r] at h
      exact ⟨w,s,e,by rw [sameReplay,r],h.1.2,h.2,h.1.1⟩
#print axioms checkedTrace
end Embedded
