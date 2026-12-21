import Sensor
import ElfBytes

namespace Weighted.Loop
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

-- Re-read every byte, including unloaded padding and metadata, independently
-- of the serializer. Only literal natural numbers enter the kernel.
open Lean in
elab "sensor_elf_literal" : term => do
  let bytes := (← IO.FS.readBinFile "firmware.elf").data.toList.map UInt8.toNat
  unless bytes == firmwareBytes do
    throwError "ElfBytes does not match firmware.elf"
  Meta.mkListLit (mkConst ``Nat) (bytes.map mkNatLit)

private noncomputable def onDisk : List Nat := sensor_elf_literal

private theorem input_exact : firmwareBytes = onDisk := by rfl

-- Only read from the first 116 bytes, after checking the whole table fits.
private def le16 (file : List Nat) (i : Nat) : Nat :=
  let word := file.drop i
  word.headD 0 + 256 * word.tail.headD 0

private def le32 (file : List Nat) (i : Nat) : Nat :=
  le16 file i + 65536 * le16 file (i + 2)

/-- Loader for these static RV32IMC ELF32 executables. We require a fixed
    two-record program header table, an identity-mapped RX segment without
    zero fill, and non-loadable RISC-V attributes. Section headers and symbol
    names do not determine what runs. -/
def loadElf (file : List Nat) : Option (Nat × List Nat) := do
  guard (116 ≤ file.length)
  guard (file.all (· < 256))
  let u := le32 file
  let h := le16 file
  guard (file.take 16 = [0x7f,69,76,70,1,1,1,0,0,0,0,0,0,0,0,0])
  guard (h 16 = 2 ∧ h 18 = 243 ∧ u 20 = 1 ∧ u 36 = 1)
  let entry := u 24
  let ph := u 28
  guard (ph = 52 ∧ h 40 = 52 ∧ h 42 = 32 ∧ h 44 = 2)
  let off := u (ph + 4)
  let size := u (ph + 16)
  guard (u ph = 1 ∧ u (ph + 8) = entry ∧ u (ph + 12) = entry)
  guard (0 < size ∧ u (ph + 20) = size ∧ u (ph + 24) = 5)
  guard (u (ph + 28) = 4096 ∧ off % 4096 = entry % 4096)
  guard (116 ≤ off ∧ off + size ≤ file.length)
  guard (0x40380000 ≤ entry ∧ entry + size ≤ 0x403c0000 ∧ entry % 4 = 0)
  let attr := ph + 32
  let count := u (attr + 16)
  guard (u attr = 0x70000003 ∧ u (attr + 4) = off + size)
  guard (u (attr + 8) = 0 ∧ u (attr + 12) = 0 ∧ u (attr + 20) = count)
  guard (u (attr + 24) = 4 ∧ u (attr + 28) = 1)
  guard (0 < count ∧ off + size + count ≤ file.length)
  return (entry, (file.drop off).take size)

/-- The complete loaded image, including gaps between code and data. -/
theorem elf_loaded : loadElf firmwareBytes = some (linkedOrigin, linkedSegment) := by
  rw [input_exact]
  first | rfl | fail "ELF load does not match the certified entry and segment"

def runElf (file : List Nat) (r : Registers) : Option (Word × Writes × Nat) := do
  let (entry, segment) ← loadElf file
  guard (entry = linkedOrigin)
  runLoaded segment r

theorem elf_boot (r : Registers) :
    runElf firmwareBytes r =
      some ((specification (BitVec.ofNat 32 0xfffffffa) fixture).1,
            (specification (BitVec.ofNat 32 0xfffffffa) fixture).2 ++ endWrites,
            pcAt 0x160) := by
  rw [runElf, elf_loaded]
  exact source_boot r

#print axioms elf_loaded
#print axioms elf_boot
end Weighted.Loop

open Lean Weighted.Loop in
run_cmd do
  let env ← getEnv
  for (name, required) in [
      (``elf_loaded, ``input_exact),
      (``elf_boot, ``elf_loaded),
      (``elf_boot, ``source_boot)] do
    let some d := env.find? name | throwError "missing {name}"
    let some body := d.value? true | throwError "missing proof {name}"
    unless body.getUsedConstants.contains required do
      throwError "missing dependency {name} -> {required}"
  logInfo "Checked ELF input and boot dependencies"
