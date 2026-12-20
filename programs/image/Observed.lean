import Image
open Lean Embedded
namespace Image

structure Observation where
  code : Table
  -- Sparse arrays store every nonzero word. Addresses count 32-bit words.
  initial : Array Row
  frames : Array Row
  finalRAM : Array Row
deriving FromJson

def expand (n : Nat) (data : Array Row) : Option (Array Nat) := do
  let mut a := Array.replicate n 0
  for r in data do
    guard (r.size == 2 && r[0]! < n && r[1]! < modulus && r[1]! != 0)
    guard (a[r[0]!]! == 0)
    a := a.set! r[0]! r[1]!
  return a

def observeRun (f : Machine → Except String Machine) (m : Machine)
    (frames : Array Row) : Option Machine := do
  let mut s := m
  for r in frames do
    s ← (f s).toOption
    guard (s.mem.extract 0 33 == r)
  return s

def agrees (p : Prog) (o : Observation) (run : Cmd → M Flow) (fetch : Nat → Option Action) : Bool :=
  (do
    guard (o.frames.size > 0)
    let m ← expand 131072 o.initial
    for i in [:o.code.size] do
      guard (m[16384+i]! == o.code[i]![0]!)
    let ram ← expand 98304 o.finalRAM
    let s : Machine := {mem := Array.replicate 32 0 ++ #[65536] ++ m}
    let t ← observeRun (step p run fetch) s o.frames
    guard (t.mem[32]! == 65536 + 4*o.code.size)
    guard (t.mem.extract 32801 131105 == ram)
    pure true : Option Bool).getD false

def verify (p : Prog) (o : Observation) : Bool :=
  valid o.code && agrees p o (compiled 256) (translated o.code)

def parsePair (prog data : String) : Except String (Prog × Observation) := do
  return (← Json.parse prog >>= fromJson?, ← Json.parse data >>= fromJson?)

def checks (prog data : String) : Bool :=
  match parsePair prog data with
  | .ok (p,o) => verify p o
  | .error _ => false

theorem both (prog data : String) (h : checks prog data = true) :
    ∃ p o, parsePair prog data = .ok (p,o) ∧ valid o.code = true ∧
    agrees p o (execute 256) (raw o.code) = true ∧
    agrees p o (compiled 256) (translated o.code) = true := by
  unfold checks at h
  cases pair : parsePair prog data with
  | error _ => simp [pair] at h
  | ok v =>
    obtain ⟨p,o⟩ := v
    simp [pair,verify] at h
    refine ⟨p,o,rfl,h.1,?_,h.2⟩
    rw [everyPC _ h.1, ← same]
    exact h.2

#print axioms both
end Image
