import Boot

namespace Weighted.Loop
open Weighted.Print
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- Each instruction window and each word must come from one loaded image.
    This predicate also rules out overlap, misalignment and PC wrapping. -/
def region (image : List Nat) (addr size : Nat) :=
  (image.drop (addr - linkedOrigin)).take size

abbrev loadedRegions (image : List Nat) : Prop :=
  0x40380000 ≤ linkedOrigin ∧ linkedOrigin + image.length ≤ 0x403c0000 ∧
  linkedOrigin % 4 = 0 ∧ mainStart % 2 = 0 ∧ weightEntry % 2 = 0 ∧
  advanceEntry % 2 = 0 ∧ bufferAddress % 4 = 0 ∧
  linkedOrigin + 12 ≤ mainStart ∧ callDisp < 2048 ∧
  mainStart + 358 ≤ weightEntry ∧ mainStart + 358 ≤ advanceEntry ∧
  (weightEntry + 8 ≤ advanceEntry ∨ advanceEntry + 4 ≤ weightEntry) ∧
  weightEntry + 8 ≤ bufferAddress ∧ advanceEntry + 4 ≤ bufferAddress ∧
  bufferAddress + 144 ≤ linkedOrigin + image.length ∧
  region image linkedOrigin 12 = entryCode ∧ region image mainStart 358 = mainCode ∧
  region image weightEntry 8 = weightCode ∧ region image advanceEntry 4 = advanceCode ∧
  region image bufferAddress 144 = linkedWords.flatMap (fun w => full w.toNat)

theorem loaded_regions : loadedRegions linkedSegment := by
  unfold loadedRegions
  decide

def runLoaded (image : List Nat) (r : Registers) : Option (Word × Writes × Nat) := do
  guard (loadedRegions image)
  entryToWait r

theorem certified_boot (r : Registers) :
    runLoaded linkedSegment r = some (observedTotal,
      (observed ++ [69,78,68,10]).map (fun w => (0x60000000, w)), pcAt 0x160) := by
  rw [runLoaded, guard, ite_eq_left loaded_regions]
  exact boot_execution r

/-- The second QEMU image has precisely the C.MV replacement in Image.lean.
    Applying the original proof to that image fails before execution. -/
theorem reject_mutant (r : Registers) :
    changedSegment = linkedSegment.set (weightEntry - linkedOrigin + 1) 0x85 ∧
    region changedSegment weightEntry 8 = changed ∧ runLoaded changedSegment r = none := by
  have bad : ¬ loadedRegions changedSegment := by
    intro h
    simp only [loadedRegions] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wrong, _⟩ := h
    exact (by decide : region changedSegment weightEntry 8 ≠ weightCode) wrong
  exact ⟨by decide, by decide, by simp [runLoaded, guard, bad]⟩

#print axioms loaded_regions
#print axioms certified_boot
#print axioms reject_mutant
end Weighted.Loop

open Lean Weighted.Loop in
run_cmd do
  let env ← getEnv
  for (name, required) in [
      (``certified_boot, ``loaded_regions),
      (``certified_boot, ``boot_execution),
      (``boot_execution, ``boot_bytes),
      (``boot_execution, ``stack_layout),
      (``boot_execution, ``fixed_buffer),
      (``boot_execution, ``exact_uart)] do
    let some decl := env.find? name | throwError "missing {name}"
    let some body := decl.value? true | throwError "missing body for {name}"
    unless body.getUsedConstants.contains required do
      throwError "missing reference {name} to {required}"
  logInfo "Checked loaded image proof references"
