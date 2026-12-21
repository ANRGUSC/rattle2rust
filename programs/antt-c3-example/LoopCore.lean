import Stream
import LoopImage

/-! RV32IMC instruction windows in firmware_main. All addresses are linked
    absolute addresses. The arithmetic leaf bodies come from Machine.lean. -/
namespace Weighted.Loop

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
  guard (pc ≥ 0x40380012)
  let offset := pc - 0x40380012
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
  if pc == 0x4038017c then
    let (dest, result) ← call weightCode r
    return (dest.toNat, result)
  if pc == 0x40380178 then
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

@[local simp] private theorem at2c : step m 0x4038002c r =
    some (0x40380030, put r 10 0x40380000) := by rfl
@[local simp] private theorem at30 : step m 0x40380030 r =
    some (0x40380034, put r 10 (r 10 + 388)) := by rfl
@[local simp] private theorem at34 : step m 0x40380034 r =
    some (0x40380036, put r 8 (addOffset 0 (-6))) := by rfl
@[local simp] private theorem at36 : step m 0x40380036 r =
    some (0x4038003a, put r 25 0x60000000) := by rfl
@[local simp] private theorem at3a : step m 0x4038003a r =
    some (0x4038003e, put r 18 83) := by rfl
@[local simp] private theorem at3e : step m 0x4038003e r =
    some (0x40380042, put r 19 85) := by rfl
@[local simp] private theorem at42 : step m 0x40380042 r =
    some (0x40380046, put r 20 77) := by rfl
@[local simp] private theorem at46 : step m 0x40380046 r =
    some (0x4038004a, put r 21 32) := by rfl
@[local simp] private theorem at4a : step m 0x4038004a r =
    some (0x4038004c, put r 22 5) := by rfl
@[local simp] private theorem at4c : step m 0x4038004c r =
    some (0x4038004e, put r 23 10) := by rfl
@[local simp] private theorem at4e : step m 0x4038004e r =
    some (0x40380052, put r 24 160) := by rfl
@[local simp] private theorem at52 : step m 0x40380052 r =
    some (0x40380056, put r 9 (r 10 + 8)) := by rfl
@[local simp] private theorem at56 : step m 0x40380056 r =
    some (0x4038005a, put r 26 (r 10 + 152)) := by rfl
@[local simp] private theorem at5a : step m 0x4038005a r =
    some (0x4038006e, r) := by rfl
@[local simp] private theorem at6a : step m 0x4038006a r =
    some ((if r 9 == r 26 then 0x40380158 else 0x4038006e), r) := by rfl
@[local simp] private theorem at6e : step m 0x4038006e r =
    some (0x40380072, put r 10 (m (r 9 + 0xfffffff8))) := by rfl
@[local simp] private theorem at72 : step m 0x40380072 r =
    some (0x40380076, put r 11 (m (r 9 + 0xfffffffc))) := by rfl
@[local simp] private theorem at76 : step m 0x40380076 r =
    some (0x40380078, put r 12 (m (r 9 + 0))) := by rfl
@[local simp] private theorem at78 : step m 0x40380078 r =
    some (0x4038007c, put r 1 0x40380078) := by rfl
@[local simp] private theorem at7c : step m 0x4038007c r =
    some (jumpTo (r 1) 260, put r 1 0x40380080) := by rfl
@[local simp] private theorem at80 : step m 0x40380080 r =
    some (0x40380082, put r 11 (r 10)) := by rfl
@[local simp] private theorem at82 : step m 0x40380082 r =
    some (0x40380084, put r 10 (r 8)) := by rfl
@[local simp] private theorem at84 : step m 0x40380084 r =
    some (0x40380088, put r 1 0x40380084) := by rfl
@[local simp] private theorem at88 : step m 0x40380088 r =
    some (jumpTo (r 1) 244, put r 1 0x4038008c) := by rfl
@[local simp] private theorem at8c : step m 0x4038008c r =
    some (0x4038008e, put r 8 (r 10)) := by rfl

@[local simp] private theorem atWeight : step m 0x4038017c r =
    some ((r 1 &&& 0xfffffffe).toNat,
      put (put r 10 (r 10 + r 11)) 10 ((r 10 + r 11) * r 12)) := by
  rw [step]
  simp [(execute r).1]

@[local simp] private theorem atAdvance : step m 0x40380178 r =
    some ((r 1 &&& 0xfffffffe).toNat, put r 10 (r 10 + r 11)) := by
  rw [step]
  simp [(execute r).2]

@[local simp] private theorem weightTarget : jumpTo 0x40380078#32 260 = 0x4038017c := by decide
@[local simp] private theorem advanceTarget : jumpTo 0x40380084#32 244 = 0x40380178 := by decide

def sample (mem : Memory) (ptr : Word) : Reading :=
  ⟨mem (ptr + 0xfffffff8), mem (ptr + 0xfffffffc), mem ptr⟩

def stable (a b : Registers) : Prop :=
  b 9 = a 9 ∧ b 26 = a 26 ∧ b 25 = a 25 ∧
  b 18 = a 18 ∧ b 19 = a 19 ∧ b 20 = a 20 ∧ b 21 = a 21 ∧
  b 22 = a 22 ∧ b 23 = a 23 ∧ b 24 = a 24

theorem head (mem : Memory) (start : Registers) :
    ∃ s, walk mem 12 0x4038006e start = some (0x4038008e, s) ∧
      stable start s ∧ s 10 = s 8 ∧
      accumulate (start 8) (sample mem (start 9)) start = some (s 8) := by
  rw [matches_parsed]
  simp [walk, put, stable, sample, advance, weighted]

theorem control (mem : Memory) (start : Registers) :
    step mem 0x4038006a start =
      some ((if start 9 = start 26 then 0x40380158 else 0x4038006e), start) := by
  simp

theorem setup (mem : Memory) (start : Registers) :
    ∃ s, walk mem 14 0x4038002c start = some (0x4038006e, s) ∧
      s 9 = 0x4038018c ∧ s 26 = 0x4038021c ∧ s 8 = 0xfffffffa ∧ s 25 = 0x60000000 ∧
      s 18 = 83 ∧ s 19 = 85 ∧ s 20 = 77 ∧ s 21 = 32 ∧
      s 22 = 5 ∧ s 23 = 10 ∧ s 24 = 160 := by
  simp [walk, put, addOffset]

#print axioms head
#print axioms control
#print axioms setup
end Weighted.Loop
