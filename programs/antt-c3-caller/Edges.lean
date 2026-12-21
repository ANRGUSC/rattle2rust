import Caller

/-! Actual linked calls into lower_row, through its return, up to the next
    call or the branch to a false epilogue. PC is an absolute ELF address.
    Loads read a stable word memory. Neither slice contains a store. -/
open RattleCaller
namespace ShapeEdges

abbrev Mem := W → W

-- Exact linked bytes checked against symbols and PT_LOAD by verify_edges.py.
def loaded : List Nat := [
  0x13, 0x56, 0x55, 0x01, 0x81, 0x45, 0x4d, 0xfa, 0x42, 0x46,
  0x05, 0x8a, 0x55, 0xd6, 0xe3, 0x15, 0x1e, 0xfb, 0xb2, 0x45,
  0x97, 0x00, 0x00, 0x00, 0xe7, 0x80, 0xc0, 0x7a, 0xaa, 0x85,
  0x22, 0x85, 0x97, 0xf0, 0xff, 0xff, 0xe7, 0x80, 0x00, 0x60
]
def parted : List Nat := [
  0x1d, 0xc5, 0x22, 0x85, 0xa6, 0x85, 0x97, 0x10, 0x00, 0x00,
  0xe7, 0x80, 0x60, 0xc6, 0xaa, 0x85, 0x4a, 0x85, 0xb2, 0x50,
  0x22, 0x54, 0x92, 0x54, 0x02, 0x59, 0xf2, 0x49, 0x62, 0x4a,
  0xd2, 0x4a, 0x42, 0x4b, 0xb2, 0x4b, 0x45, 0x61, 0x17, 0x03,
  0x00, 0x00, 0x67, 0x00, 0x63, 0xaa
]

-- Discontiguous read-only instruction windows. The helper shares its bytes
-- with Caller.execute_lower. Its return is executed here, not abstracted.
def readByte (pc : Nat) : Option Nat :=
  if 0x4038175e ≤ pc ∧ pc < 0x40381786 then loaded[pc - 0x4038175e]?
  else if 0x403812b2 ≤ pc ∧ pc < 0x403812e0 then parted[pc - 0x403812b2]?
  else if 0x40381f1e ≤ pc ∧ pc < 0x40381f28 then code[pc - 0x40381f1e + 24]?
  else none

inductive Instruction
  | core (op : Op)
  | lwsp (rd offset : Nat)
  | addi16sp (imm : Int)
  | andi (rd : Nat) (imm : Int)
  | bne (s t : Nat) (off : Int)
  | jalr (d s : Nat) (off : Int)

def decodeEdge (w : Nat) : Option (Nat × Instruction) := do
  let rd := bits w 7 5
  let rs := bits w 15 5
  if w < 65536 && bits w 0 2 == 2 && bits w 13 3 == 2 && rd != 0 then
    return (2, .lwsp rd (bits w 2 2 * 64 + bits w 12 1 * 32 + bits w 4 3 * 4))
  else if w < 65536 && bits w 0 2 == 1 && bits w 13 3 == 3 && rd == 2 then
    let imm := bits w 12 1 * 512 + bits w 3 2 * 128 + bits w 5 1 * 64 +
      bits w 2 1 * 32 + bits w 6 1 * 16
    guard (imm != 0)
    return (2, .addi16sp (signed imm 10))
  else if w < 65536 && bits w 0 2 == 1 && bits w 13 3 == 4 && bits w 10 2 == 2 then
    return (2, .andi (8 + bits w 7 3) (signed (bits w 12 1 * 32 + bits w 2 5) 6))
  else if bits w 0 7 == 0x63 && bits w 12 3 == 1 then
    let off := bits w 31 1 * 4096 + bits w 7 1 * 2048 +
      bits w 25 6 * 32 + bits w 8 4 * 2
    return (4, .bne rs (bits w 20 5) (signed off 13))
  else if bits w 0 7 == 0x67 && bits w 12 3 == 0 then
    return (4, .jalr rd rs (signed (bits w 20 12) 12))
  else
    let (size, op) ← decode w
    return (size, .core op)

def fetchEdge (pc : Nat) : Option (Nat × Instruction) := do
  let x ← readByte pc
  let y ← readByte (pc + 1)
  let h := x + 256*y
  if h % 4 != 3 then decodeEdge h else
    let z ← readByte (pc + 2)
    let w ← readByte (pc + 3)
    decodeEdge (h + 65536*z + 16777216*w)

inductive Boundary
  | pair (func index ra sp : W)
  | loadedExit (a1 : W)
  | partedExit (a0 : W)

def reg (r : R) (s : Nat) : W := if s = 0 then 0 else r s
def target (base : W) (off : Int) : Nat := ((base + BitVec.ofInt 32 off) &&& 0xfffffffe).toNat
def rel (pc : Nat) (off : Int) : W := BitVec.ofInt 32 ((pc : Int) + off)

def run : Nat → Nat → R → Mem → Option Boundary
  | 0, _, _, _ => none
  | n+1, pc, r, m => do
    if pc == 0x40380d7e then return .pair (r 10) (r 11) (r 1) (r 2)
    if pc == 0x40381716 then return .loadedExit (r 11)
    if pc == 0x403812e0 then return .partedExit (r 10)
    let (size, i) ← fetchEdge pc
    let next := pc + size
    match i with
    | .core (.bez s off) => run n (if reg r s == 0 then (rel pc off).toNat else next) r m
    | .core (.bnz s off) => run n (if reg r s != 0 then (rel pc off).toNat else next) r m
    | .core (.srli d s k) => run n next (upd r d (reg r s >>> k)) m
    | .core (.mv d s) => run n next (upd r d (reg r s)) m
    | .core (.auipc d off) => run n next (upd r d (rel pc off)) m
    | .core (.li d imm) => run n next (upd r d (BitVec.ofInt 32 imm)) m
    | .core (.sltu d s t) =>
      run n next (upd r d (if reg r s < reg r t then 1 else 0)) m
    | .core (.sub d s) => run n next (upd r d (reg r d - reg r s)) m
    | .core .ret => run n (target (r 1) 0) r m
    | .core (.tail ..) => none -- handled by jalr above
    | .lwsp d off => run n next (upd r d (m (r 2 + BitVec.ofNat 32 off))) m
    | .addi16sp imm => run n next (upd r 2 (r 2 + BitVec.ofInt 32 imm)) m
    | .andi d imm => run n next (upd r d (reg r d &&& BitVec.ofInt 32 imm)) m
    | .bne s t off => run n (if reg r s != reg r t then (rel pc off).toNat else next) r m
    | .jalr d s off =>
      run n (target (reg r s) off) (upd r d (BitVec.ofNat 32 next)) m

-- One-step equations are by definitional equality, including decoding,
-- branch immediates, absolute link addresses and instruction lengths.
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

@[local simp] private theorem step175e (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x4038175e r m = run n 0x40381762 (upd r 12 (r 10 >>> 21)) m := by rfl
@[local simp] private theorem step1762 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381762 r m = run n 0x40381764 (upd r 11 0) m := by rfl
@[local simp] private theorem step1764 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381764 r m = run n (if r 12 != 0 then 0x40381716 else 0x40381766) r m := by rfl
@[local simp] private theorem step1766 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381766 r m = run n 0x40381768 (upd r 12 (m (r 2 + 16))) m := by rfl
@[local simp] private theorem step1768 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381768 r m = run n 0x4038176a (upd r 12 (r 12 &&& 1)) m := by rfl
@[local simp] private theorem step176a (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x4038176a r m = run n (if r 12 == 0 then 0x40381716 else 0x4038176c) r m := by rfl
@[local simp] private theorem step176c (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x4038176c r m = run n (if r 28 != r 17 then 0x40381716 else 0x40381770) r m := by rfl
@[local simp] private theorem step1770 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381770 r m = run n 0x40381772 (upd r 11 (m (r 2 + 12))) m := by rfl
@[local simp] private theorem step1772 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381772 r m = run n 0x40381776 (upd r 1 0x40381772) m := by rfl
@[local simp] private theorem step1776 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381776 r m = run n (target (r 1) 1964) (upd r 1 0x4038177a) m := by rfl
@[local simp] private theorem step177a (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x4038177a r m = run n 0x4038177c (upd r 11 (r 10)) m := by rfl
@[local simp] private theorem step177c (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x4038177c r m = run n 0x4038177e (upd r 10 (r 8)) m := by rfl
@[local simp] private theorem step177e (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x4038177e r m = run n 0x40381782 (upd r 1 0x4038077e) m := by rfl
@[local simp] private theorem step1782 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381782 r m = run n (target (r 1) 1536) (upd r 1 0x40381786) m := by rfl
@[local simp] private theorem step12b2 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812b2 r m = run n (if r 10 == 0 then 0x403812e0 else 0x403812b4) r m := by rfl
@[local simp] private theorem step12b4 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812b4 r m = run n 0x403812b6 (upd r 10 (r 8)) m := by rfl
@[local simp] private theorem step12b6 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812b6 r m = run n 0x403812b8 (upd r 11 (r 9)) m := by rfl
@[local simp] private theorem step12b8 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812b8 r m = run n 0x403812bc (upd r 1 0x403822b8) m := by rfl
@[local simp] private theorem step12bc (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812bc r m = run n (target (r 1) (-922)) (upd r 1 0x403812c0) m := by rfl
@[local simp] private theorem step12c0 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812c0 r m = run n 0x403812c2 (upd r 11 (r 10)) m := by rfl
@[local simp] private theorem step12c2 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812c2 r m = run n 0x403812c4 (upd r 10 (r 18)) m := by rfl
@[local simp] private theorem step12c4 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812c4 r m = run n 0x403812c6 (upd r 1 (m (r 2 + 44))) m := by rfl
@[local simp] private theorem step12c6 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812c6 r m = run n 0x403812c8 (upd r 8 (m (r 2 + 40))) m := by rfl
@[local simp] private theorem step12c8 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812c8 r m = run n 0x403812ca (upd r 9 (m (r 2 + 36))) m := by rfl
@[local simp] private theorem step12ca (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812ca r m = run n 0x403812cc (upd r 18 (m (r 2 + 32))) m := by rfl
@[local simp] private theorem step12cc (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812cc r m = run n 0x403812ce (upd r 19 (m (r 2 + 28))) m := by rfl
@[local simp] private theorem step12ce (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812ce r m = run n 0x403812d0 (upd r 20 (m (r 2 + 24))) m := by rfl
@[local simp] private theorem step12d0 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812d0 r m = run n 0x403812d2 (upd r 21 (m (r 2 + 20))) m := by rfl
@[local simp] private theorem step12d2 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812d2 r m = run n 0x403812d4 (upd r 22 (m (r 2 + 16))) m := by rfl
@[local simp] private theorem step12d4 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812d4 r m = run n 0x403812d6 (upd r 23 (m (r 2 + 12))) m := by rfl
@[local simp] private theorem step12d6 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812d6 r m = run n 0x403812d8 (upd r 2 (r 2 + 48)) m := by rfl
@[local simp] private theorem step12d8 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812d8 r m = run n 0x403812dc (upd r 6 0x403812d8) m := by rfl
@[local simp] private theorem step12dc (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812dc r m = run n (target (r 6) (-1370)) (upd r 0 0x403812e0) m := by
  have f : fetchEdge 0x403812dc = some (4, .jalr 0 6 (-1370)) := by rfl
  rw [run]
  simp [f, reg]
@[local simp] private theorem step1f1e (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381f1e r m = run n (if r 11 == 0 then 0x40381f26 else 0x40381f20) r m := by rfl
@[local simp] private theorem step1f20 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381f20 r m = run n 0x40381f24 (upd r 11 (if 0 < r 10 then 1 else 0)) m := by rfl
@[local simp] private theorem step1f24 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381f24 r m = run n 0x40381f26 (upd r 10 (r 10 - r 11)) m := by rfl
@[local simp] private theorem step1f26 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381f26 r m = run n (target (r 1) 0) r m := by rfl
@[local simp] private theorem step1716 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40381716 r m = some (.loadedExit (r 11)) := by rfl
@[local simp] private theorem step12e0 (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x403812e0 r m = some (.partedExit (r 10)) := by rfl
@[local simp] private theorem stepd7e (n : Nat) (r : R) (m : Mem) :
    run (n+1) 0x40380d7e r m = some (.pair (r 10) (r 11) (r 1) (r 2)) := by rfl
@[local simp] private theorem jump0 : target 0x40381772#32 (1964) = 0x40381f1e := by decide
@[local simp] private theorem jump1 : target 0x4038077e#32 (1536) = 0x40380d7e := by decide
@[local simp] private theorem jump2 : target 0x403822b8#32 (-922) = 0x40381f1e := by decide
@[local simp] private theorem jump3 : target 0x403812d8#32 (-1370) = 0x40380d7e := by decide
@[local simp] private theorem jump4 : target 0x4038177a#32 (0) = 0x4038177a := by decide
@[local simp] private theorem jump5 : target 0x403812c0#32 (0) = 0x403812c0 := by decide

private theorem shiftGuard (row : W) : (row >>> 21) = 0#32 ↔ row < 2097152#32 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.lt_def]
  change row.toNat / 2097152 = 0 ↔ row.toNat < 2097152
  omega

private theorem zeroGuard (row : W) : 0#32 < row ↔ row ≠ 0#32 := by
  rw [BitVec.lt_def, ne_eq, BitVec.toNat_eq]
  change 0 < row.toNat ↔ ¬ row.toNat = 0
  omega

-- The first two tests after capacity use the low bit of the spilled
-- comparison and the last address component. This is not a theorem about
-- how those inputs are computed earlier in was_loaded_alone.
def eligible (r : R) (m : Mem) : Prop :=
  r 10 < 2097152 ∧ m (r 2 + 16) &&& 1 ≠ 0 ∧ r 28 = r 17

instance (r : R) (m : Mem) : Decidable (eligible r m) := by
  unfold eligible; infer_instance

theorem loaded_execution (r : R) (m : Mem) :
    run 24 0x4038175e r m =
      some (if eligible r m then
        .pair (r 8) (selected (m (r 2 + 12) != 0) (r 10)) 0x40381786 (r 2)
      else .loadedExit 0) := by
  by_cases b : r 10 < 2097152#32
  · by_cases a : m (r 2 + 16#32) &&& 1#32 = 0#32
    · simp [upd, eligible, shiftGuard, b, a]
    · by_cases d : r 28 = r 17
      · by_cases h : m (r 2 + 12#32) = 0#32 <;> by_cases z : r 10 = 0#32 <;>
          simp [upd, eligible, shiftGuard, zeroGuard, selected, b, a, d, h, z]
      · simp [upd, eligible, shiftGuard, b, a, d]
  · simp [upd, eligible, shiftGuard, b]

theorem parted_execution (r : R) (m : Mem) :
    run 24 0x403812b2 r m =
      some (if r 10 = 0 then .partedExit 0 else
        .pair (r 18) (selected (r 9 != 0) (r 8)) (m (r 2 + 44)) (r 2 + 48)) := by
  by_cases a : r 10 = 0#32
  · simp [a]
  · by_cases h : r 9 = 0#32 <;> by_cases z : r 8 = 0#32 <;>
      simp [upd, selected, zeroGuard, a, h, z]

theorem loaded_edge (r : R) (m : Mem) (func index ra sp : W)
    (h : run 24 0x4038175e r m = some (.pair func index ra sp)) :
    index = selected (m (r 2 + 12) != 0) (r 10) ∧ r 10 < 2097152 := by
  rw [loaded_execution] at h
  split at h
  · rename_i gate
    cases h
    exact ⟨rfl, gate.1⟩
  · cases h

theorem parted_edge (r : R) (m : Mem) (func index ra sp : W)
    (h : run 24 0x403812b2 r m = some (.pair func index ra sp)) :
    index = selected (r 9 != 0) (r 8) := by
  rw [parted_execution] at h
  split at h
  · cases h
  · cases h
    rfl

#print axioms loaded_execution
#print axioms parted_execution
#print axioms loaded_edge
#print axioms parted_edge
end ShapeEdges
