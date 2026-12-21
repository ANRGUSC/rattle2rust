import Stream
import LoopImage

/-! RV32IMC instruction windows in firmware_main. All addresses are linked
    absolute addresses. The arithmetic leaf bodies come from Machine.lean. -/
namespace Weighted.Loop

-- All absolute addresses are supplied by the loaded ELF. Instruction
-- offsets in this proof are relative to the firmware_main symbol.
def pcAt (offset : Nat) : Nat := mainStart + offset
def linkAt (offset : Nat) : Word := BitVec.ofNat 32 (pcAt offset)
def sampleStart : Word := BitVec.ofNat 32 bufferAddress
def ticksStart : Word := sampleStart + 8
def ticksLimit : Word := sampleStart + 152
def sampleHigh : Word := BitVec.ofNat 32 (bufferAddress / 4096 * 4096)
def sampleLow : Word := BitVec.ofNat 32 (bufferAddress % 4096)
def weightDisp : Int := Int.ofNat (weightEntry - pcAt 0x66)
def advanceDisp : Int := Int.ofNat (advanceEntry - pcAt 0x72)

abbrev Memory := Word → Word

inductive Inst
  | load (d s : Nat) (off : Int)
  | addi (d s : Nat) (imm : Int)
  | lui (d : Nat) (imm : Word)
  | auipc (d : Nat) (imm : Word)
  | jalr (d s : Nat) (imm : Int)
  | jump (off : Int)
  | beq (s t : Nat) (off : Int)
  | mv (d s : Nat)

def bits (x shift width : Nat) := (x >>> shift) &&& ((1 <<< width) - 1)
def sx (x width : Nat) : Int :=
  if x < (1 <<< (width-1) : Nat) then x else (x : Int) - (1 <<< width : Nat)

def fetch (pc : Nat) : Option (Nat × Inst) := do
  guard (pc ≥ mainStart)
  let offset := pc - mainStart
  let x ← mainCode[offset]?
  let y ← mainCode[offset+1]?
  let h := x + 256*y
  if h % 4 != 3 then
    let d := bits h 7 5
    let s := bits h 2 5
    if h &&& 0xf003 == 0x8002 && d != 0 && s != 0 then
      return (2, .mv d s)
    else if h &&& 0xe003 == 0x4000 then
      let off := bits h 5 1 * 64 + bits h 10 3 * 8 + bits h 6 1 * 4
      return (2, .load (8 + bits h 2 3) (8 + bits h 7 3) off)
    else if h &&& 0xe003 == 0x4001 && d != 0 then
      return (2, .addi d 0 (sx (bits h 12 1 * 32 + s) 6))
    else if h &&& 0xe003 == 0xa001 then
      let off := bits h 12 1 * 2048 + bits h 8 1 * 1024 + bits h 9 2 * 256 +
        bits h 6 1 * 128 + bits h 7 1 * 64 + bits h 2 1 * 32 + bits h 11 1 * 16 +
        bits h 3 3 * 2
      return (2, .jump (sx off 12))
    else none
  else
    let z ← mainCode[offset+2]?
    let u ← mainCode[offset+3]?
    let w := h + 65536*z + 16777216*u
    let d := bits w 7 5
    let s := bits w 15 5
    let imm := sx (bits w 20 12) 12
    let upper := BitVec.ofNat 32 (w &&& 0xfffff000)
    if w &&& 0x707f == 0x2003 then return (4, .load d s imm)
    else if w &&& 0x707f == 0x13 then return (4, .addi d s imm)
    else if w &&& 0x7f == 0x37 then return (4, .lui d upper)
    else if w &&& 0x7f == 0x17 then return (4, .auipc d upper)
    else if w &&& 0x707f == 0x67 then return (4, .jalr d s imm)
    else if w &&& 0x707f == 0x63 then
      let off := bits w 31 1 * 4096 + bits w 7 1 * 2048 +
        bits w 25 6 * 32 + bits w 8 4 * 2
      return (4, .beq s (bits w 20 5) (sx off 13))
    else none

def readReg (r : Registers) (i : Nat) : Word := if i = 0 then 0 else r i
def addOffset (base : Word) (imm : Int) := base + BitVec.ofInt 32 imm
def branch (pc : Nat) (off : Int) := (addOffset (BitVec.ofNat 32 pc) off).toNat
def jumpTo (addr : Word) (off : Int) := ((addOffset addr off) &&& 0xfffffffe).toNat

-- The two validated leaves execute as a single transition each. Both
-- transfer control to the PC returned by the decoder, not a fixed label.
def step (m : Memory) (pc : Nat) (r : Registers) : Option (Nat × Registers) := do
  if pc == weightEntry then
    let (dest, result) ← call weightCode r
    return (dest.toNat, result)
  if pc == advanceEntry then
    let (dest, result) ← call advanceCode r
    return (dest.toNat, result)
  let (size, i) ← fetch pc
  let next := pc + size
  match i with
  | .load d s off => return (next, put r d (m (addOffset (readReg r s) off)))
  | .addi d s imm => return (next, put r d (addOffset (readReg r s) imm))
  | .lui d imm => return (next, put r d imm)
  | .auipc d imm => return (next, put r d (BitVec.ofNat 32 pc + imm))
  | .jalr d s imm => return (jumpTo (readReg r s) imm, put r d (BitVec.ofNat 32 next))
  | .jump off => return (branch pc off, r)
  | .beq s t off => return (if readReg r s == readReg r t then branch pc off else next, r)
  | .mv d s => return (next, put r d (readReg r s))

def walk (m : Memory) : Nat → Nat → Registers → Option (Nat × Registers)
  | 0, pc, r => some (pc, r)
  | n+1, pc, r => do
    let (next, s) ← step m pc r
    walk m n next s

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable (m : Memory) (r : Registers)

@[local simp] private theorem at1a : step m (pcAt 0x1a) r =
    some (pcAt 0x1e, put r 10 sampleHigh) := by rfl
@[local simp] private theorem at1e : step m (pcAt 0x1e) r =
    some (pcAt 0x22, put r 10 (r 10 + sampleLow)) := by rfl
@[local simp] private theorem at22 : step m (pcAt 0x22) r =
    some (pcAt 0x24, put r 8 (addOffset 0 (-6))) := by rfl
@[local simp] private theorem at24 : step m (pcAt 0x24) r =
    some (pcAt 0x28, put r 25 0x60000000) := by rfl
@[local simp] private theorem at28 : step m (pcAt 0x28) r =
    some (pcAt 0x2c, put r 18 83) := by rfl
@[local simp] private theorem at2c : step m (pcAt 0x2c) r =
    some (pcAt 0x30, put r 19 85) := by rfl
@[local simp] private theorem at30 : step m (pcAt 0x30) r =
    some (pcAt 0x34, put r 20 77) := by rfl
@[local simp] private theorem at34 : step m (pcAt 0x34) r =
    some (pcAt 0x38, put r 21 32) := by rfl
@[local simp] private theorem at38 : step m (pcAt 0x38) r =
    some (pcAt 0x3a, put r 22 5) := by rfl
@[local simp] private theorem at3a : step m (pcAt 0x3a) r =
    some (pcAt 0x3c, put r 23 10) := by rfl
@[local simp] private theorem at3c : step m (pcAt 0x3c) r =
    some (pcAt 0x40, put r 24 160) := by rfl
@[local simp] private theorem at40 : step m (pcAt 0x40) r =
    some (pcAt 0x44, put r 9 (r 10 + 8)) := by rfl
@[local simp] private theorem at44 : step m (pcAt 0x44) r =
    some (pcAt 0x48, put r 26 (r 10 + 152)) := by rfl
@[local simp] private theorem at48 : step m (pcAt 0x48) r =
    some (pcAt 0x5c, r) := by rfl
@[local simp] private theorem at58 : step m (pcAt 0x58) r =
    some ((if r 9 == r 26 then pcAt 0x146 else pcAt 0x5c), r) := by rfl
@[local simp] private theorem at5c : step m (pcAt 0x5c) r =
    some (pcAt 0x60, put r 10 (m (r 9 + 0xfffffff8))) := by rfl
@[local simp] private theorem at60 : step m (pcAt 0x60) r =
    some (pcAt 0x64, put r 11 (m (r 9 + 0xfffffffc))) := by rfl
@[local simp] private theorem at64 : step m (pcAt 0x64) r =
    some (pcAt 0x66, put r 12 (m (r 9 + 0))) := by rfl
@[local simp] private theorem at66 : step m (pcAt 0x66) r =
    some (pcAt 0x6a, put r 1 (linkAt 0x66)) := by rfl
@[local simp] private theorem at6a : step m (pcAt 0x6a) r =
    some (jumpTo (r 1) weightDisp, put r 1 (linkAt 0x6e)) := by rfl
@[local simp] private theorem at6e : step m (pcAt 0x6e) r =
    some (pcAt 0x70, put r 11 (r 10)) := by rfl
@[local simp] private theorem at70 : step m (pcAt 0x70) r =
    some (pcAt 0x72, put r 10 (r 8)) := by rfl
@[local simp] private theorem at72 : step m (pcAt 0x72) r =
    some (pcAt 0x76, put r 1 (linkAt 0x72)) := by rfl
@[local simp] private theorem at76 : step m (pcAt 0x76) r =
    some (jumpTo (r 1) advanceDisp, put r 1 (linkAt 0x7a)) := by rfl
@[local simp] private theorem at7a : step m (pcAt 0x7a) r =
    some (pcAt 0x7c, put r 8 (r 10)) := by rfl

@[local simp] private theorem atWeight : step m weightEntry r =
    some ((r 1 &&& 0xfffffffe).toNat,
      put (put r 10 (r 10 + r 11)) 10 ((r 10 + r 11) * r 12)) := by
  rw [step]
  simp [(execute r).1]

@[local simp] private theorem atAdvance : step m advanceEntry r =
    some ((r 1 &&& 0xfffffffe).toNat, put r 10 (r 10 + r 11)) := by
  rw [step]
  simp [(execute r).2, show advanceEntry ≠ weightEntry by decide]

@[local simp] private theorem weightTarget : jumpTo (linkAt 0x66) weightDisp = weightEntry := by decide
@[local simp] private theorem advanceTarget : jumpTo (linkAt 0x72) advanceDisp = advanceEntry := by decide

@[local simp] private theorem weightReturn :
    (linkAt 0x6e).toNat &&& 0xfffffffe = pcAt 0x6e := by decide
@[local simp] private theorem advanceReturn :
    (linkAt 0x7a).toNat &&& 0xfffffffe = pcAt 0x7a := by decide

def sample (mem : Memory) (ptr : Word) : Reading :=
  ⟨mem (ptr + 0xfffffff8), mem (ptr + 0xfffffffc), mem ptr⟩

def stable (a b : Registers) : Prop :=
  b 9 = a 9 ∧ b 26 = a 26 ∧ b 25 = a 25 ∧
  b 18 = a 18 ∧ b 19 = a 19 ∧ b 20 = a 20 ∧ b 21 = a 21 ∧
  b 22 = a 22 ∧ b 23 = a 23 ∧ b 24 = a 24

theorem head (mem : Memory) (start : Registers) :
    ∃ s, walk mem 12 (pcAt 0x5c) start = some (pcAt 0x7c, s) ∧
      stable start s ∧ s 10 = s 8 ∧
      accumulate (start 8) (sample mem (start 9)) start = some (s 8) := by
  rw [matches_parsed]
  simp [walk, put, stable, sample, advance, weighted]

theorem control (mem : Memory) (start : Registers) :
    step mem (pcAt 0x58) start =
      some ((if start 9 = start 26 then pcAt 0x146 else pcAt 0x5c), start) := by
  simp

theorem setup (mem : Memory) (start : Registers) :
    ∃ s, walk mem 14 (pcAt 0x1a) start = some (pcAt 0x5c, s) ∧
      s 9 = ticksStart ∧ s 26 = ticksLimit ∧ s 8 = 0xfffffffa ∧ s 25 = 0x60000000 ∧
      s 18 = 83 ∧ s 19 = 85 ∧ s 20 = 77 ∧ s 21 = 32 ∧
      s 22 = 5 ∧ s 23 = 10 ∧ s 24 = 160 := by
  simp [walk, put, addOffset] <;> decide

#print axioms head
#print axioms control
#print axioms setup
end Weighted.Loop
