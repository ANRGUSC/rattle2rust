import Compile
open Embedded Lean

namespace Image

-- An independent binary decoder. Translation uses textual GNU disassembly.
structure Action where
  event : Nat
  arg : Nat
deriving BEq, Repr, DecidableEq

def bits (x lo width : Nat) := x >>> lo &&& ((1 <<< width) - 1)

def sx (x n : Nat) : Nat :=
  if x < (1 <<< (n-1)) then x else x + modulus - (1 <<< n)

def pack (op d a b k : Nat) (imm := false) : Action :=
  ⟨d + 32*a + 1024*b + 32768*op + (if imm then 2097152 else 0), k⟩

def decode (w : Nat) : Option Action := do
  guard (w < modulus)
  let d := bits w 7 5
  let a := bits w 15 5
  let b := bits w 20 5
  let f := bits w 12 3
  let g := bits w 25 7
  let i := sx (bits w 20 12) 12
  let u := bits w 12 20 <<< 12
  let top := bits w 31 1
  let alu := #[0,2,4,3,5,6,8,9]
  match bits w 0 7 with
  | 55 => return pack 0 d 0 0 u true
  | 23 => return pack 16 d 0 0 u
  | 111 =>
    let offset := top*1048576 + bits w 12 8*4096 + bits w 20 1*2048 + bits w 21 10*2
    return pack 17 d 0 0 (sx offset 21)
  | 103 => guard (f == 0); return pack 18 d a 0 i
  | 99 =>
    let offset := top*4096 + bits w 7 1*2048 + bits w 25 6*32 + bits w 8 4*2
    guard (f < 2 || f >= 4)
    return pack (if f < 2 then f+19 else f+17) 0 a b (sx offset 13)
  | 3 =>
    guard (f <= 2 || f == 4 || f == 5)
    return pack (if f <= 2 then f+25 else f+24) d a 0 i
  | 35 =>
    guard (f <= 2)
    return pack (30+f) 0 a b (sx (g*32+d) 12)
  | 19 =>
    if f == 1 || f == 5 then
      guard (g == 0 || (f == 5 && g == 32))
      return pack (if g == 32 then 7 else alu[f]!) d a 0 b true
    return pack alu[f]! d a 0 i true
  | 51 =>
    if g == 0 then return pack alu[f]! d a b 0
    if g == 32 && f == 0 then return pack 1 d a b 0
    if g == 32 && f == 5 then return pack 7 d a b 0
    guard (g == 1 && (f == 0 || f >= 4))
    return pack (if f == 0 then 10 else 7+f) d a b 0
  | 15 => guard (w == 0x8330000f); return pack 33 0 0 0 0
  | _ => none

abbrev Table := Array (Array Nat)
def valid (t : Table) : Bool :=
  t.size > 0 && t.size <= 16384 && t.all (fun r =>
    r.size == 3 && decide (decode r[0]! = some ⟨r[1]!,r[2]!⟩))

def lookupRow (t : Table) (pc : Nat) : Option (Array Nat) := do
  guard (pc >= 65536 && pc % 4 == 0)
  t[(pc-65536)/4]?

def raw (t : Table) (pc : Nat) : Option Action := do
  let row ← lookupRow t pc
  decode row[0]!

def translated (t : Table) (pc : Nat) : Option Action := do
  let row ← lookupRow t pc
  return ⟨row[1]!,row[2]!⟩

theorem everyPC (t : Table) (ok : valid t = true) : raw t = translated t := by
  funext pc
  simp only [valid,Bool.and_eq_true,Array.all_eq_true] at ok
  unfold raw translated lookupRow
  by_cases h : pc >= 65536 ∧ pc % 4 = 0
  · simp [h.1,h.2]
    cases e : t[(pc-65536)/4]? with
    | none => rfl
    | some r =>
      obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp e
      exact of_decide_eq_true (ok.2 _ h).2
  · simp [show ¬(65536 ≤ pc ∧ pc % 4 = 0) from h]; rfl

structure Prog where
  slots : Nat
  body : Cmd
deriving FromJson

def step (p : Prog) (run : Cmd → M Flow) (fetch : Nat → Option Action)
    (s : Machine) : Except String Machine := do
  let some pc := s.mem[32]? | throw "pc"
  let some x := fetch pc | throw "fetch"
  let reg := #[x.event,x.arg] ++ Array.replicate (p.slots-2) 0
  let (_,t) ← run p.body {s with reg}
  return t

def steps (f : Machine → Except String Machine) : Nat → Machine → Except String Machine
  | 0,s => .ok s
  | n+1,s => do steps f n (← f s)

-- Includes all input states, calls, indirect jumps, memory errors and fetch failures.
-- Both sides use the same Rattle instruction primitives.
theorem refinement (t : Table) (ok : valid t = true) (p : Prog) (fuel n : Nat) (s : Machine) :
    steps (step p (compiled fuel) (translated t)) n s =
    steps (step p (execute fuel) (raw t)) n s := by
  rw [same,everyPC t ok]

#print axioms refinement
end Image

namespace Image

def tables (s : String) : Array Table :=
  ((Json.parse s >>= fromJson? : Except String (Array Table)).toOption).getD #[]

def audit (s : String) (n : Nat) : Bool :=
  let ts := tables s
  ts.size == n && ts.all valid

theorem allImages (s : String) (n : Nat) (h : audit s n = true)
    (j : Nat) (hj : j < n) (p : Prog) (fuel k : Nat) (m : Machine) :
    let t := (tables s)[j]!
    steps (step p (compiled fuel) (translated t)) k m =
    steps (step p (execute fuel) (raw t)) k m := by
  simp only [audit,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true] at h
  have hj' : j < (tables s).size := by rw [h.1]; exact hj
  dsimp only
  rw [getElem!_pos (tables s) j hj']
  exact refinement _ (h.2 j hj') _ _ _ _
end Image
