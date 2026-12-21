import Linked
import BootImage

namespace Weighted.Loop
open Weighted.Print

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

-- Small straight-line instruction templates, checked byte-for-byte against
-- the loaded image. All immediates here are fixed by the linker layout.
def stackBase : Word := 0x3fcc0000

def callDisp : Nat := mainStart - (linkedOrigin + 4)

def entryBytes : List Nat :=
  -- LUI sp, stackBase; AUIPC ra,0; JALR ra,callDisp(ra)
  full (stackBase.toNat + 2*128 + 0x37) ++ full (128 + 0x17) ++
    full (callDisp*1048576 + 32768 + 128 + 0x67)

def frameSize : Nat := 48

def adjustSP (n : Nat) : List Nat :=
  let k := 1024 - n
  half (0x6101 + bits k 9 1 * 4096 + bits k 4 1 * 64 +
    bits k 6 1 * 32 + bits k 7 2 * 8 + bits k 5 1 * 4)

def saves : List (Nat × Nat) :=
  [(1,44), (8,40), (9,36), (18,32), (19,28), (20,24),
   (21,20), (22,16), (23,12), (24,8), (25,4), (26,0)]

def stackBytes (op : Nat × Nat) : List Nat :=
  -- C.SWSP rs2, offset(sp)
  half (0xc002 + op.1 * 4 + bits op.2 2 4 * 512 + bits op.2 6 2 * 128)

def frameRegs (r : Registers) : Registers :=
  put (put r 1 (BitVec.ofNat 32 (linkedOrigin + 12))) 2 (stackBase - BitVec.ofNat 32 frameSize)

def frameWrites (r : Registers) : Writes :=
  saves.map fun (src, off) => (r 2 + BitVec.ofNat 32 off, r src)

def applyWrites (m : Memory) (ws : Writes) : Memory :=
  ws.foldl (fun mem w p => if p = w.1 then w.2 else mem p) m

def framed (r : Registers) : Memory := applyWrites memory (frameWrites (frameRegs r))

def trailer : List Nat := [69, 78, 68, 10]

def endOp (v : Nat) : List Nat :=
  -- ADDI x11,zero,v or C.LI x11,v followed by C.SW x11,0(x10).
  (if v < 32 then half (0x4001 + 11*128 + v*4) else imm 11 0 0 v) ++
    half (0xc000 + (10-8)*128 + (11-8)*4)

def uartAddress : Word := 0x60000000

def endBytes : List Nat :=
  full (uartAddress.toNat + 10*128 + 0x37) ++ trailer.flatMap endOp

def endWrites : Writes := trailer.map fun v => (uartAddress, BitVec.ofNat 32 v)

abbrev bootImage : Prop :=
  entryCode = entryBytes ∧
  jumpTo (BitVec.ofNat 32 (linkedOrigin + 4)) (Int.ofNat callDisp) = mainStart ∧
  (mainCode.take 26 = adjustSP frameSize ++ saves.flatMap stackBytes) ∧
  (mainCode.drop 0x146).take 30 = endBytes ++ full 0x10500073 ∧
  (pcAt 0x146) + endBytes.length = (pcAt 0x160)

theorem boot_bytes : bootImage := by
  unfold bootImage
  decide

theorem stack_region (r : Registers) :
    (frameWrites (frameRegs r)).map Prod.fst =
      [0x3fcbfffc, 0x3fcbfff8, 0x3fcbfff4, 0x3fcbfff0, 0x3fcbffec, 0x3fcbffe8,
       0x3fcbffe4, 0x3fcbffe0, 0x3fcbffdc, 0x3fcbffd8, 0x3fcbffd4, 0x3fcbffd0] := by
  rfl

-- The stack writes are modeled, not assumed disjoint from the sample array.
private theorem unchanged (m : Memory) (ws : Writes) (p : Word)
    (h : p ∉ ws.map Prod.fst) : applyWrites m ws p = m p := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [applyWrites, List.foldl_cons]
    rw [← applyWrites, ih _ h.2]
    simp [h.1]

private theorem untouched (r : Registers) (p : Word) (hp : 0x40380000 ≤ p) :
    framed r p = memory p := by
  unfold framed
  apply unchanged
  rw [stack_region]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.le_def] at hp
  intro h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> contradiction

theorem stack_layout (r : Registers) :
    layout (framed r) ticksStart ticksLimit fixture := by
  simp [fixture, layout, sample, untouched, memory, linkedWords, sampleStart, ticksStart, ticksLimit, bufferAddress]

-- Stop at the first WFI. UART is a log of stores, independent of RAM.
def entryToWait (r : Registers) : Option (Word × Writes × Nat) := do
  guard bootImage
  let (total, writes) ← firmware (framed r) (frameRegs r)
  return (total, writes ++ endWrites, (pcAt 0x146) + endBytes.length)

theorem boot_execution (r : Registers) :
    entryToWait r = some (observedTotal,
      (observed ++ [69,78,68,10]).map (fun w => (0x60000000, w)), (pcAt 0x160)) := by
  rw [entryToWait, fixed_buffer (framed r) fixture (frameRegs r) (by decide) (stack_layout r),
      exact_uart]
  rw [guard, ite_eq_left boot_bytes, List.map_append]
  rfl

#print axioms boot_bytes
#print axioms stack_region
#print axioms stack_layout
#print axioms boot_execution
end Weighted.Loop
