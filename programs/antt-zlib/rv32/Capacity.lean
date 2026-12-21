import Init

/- The firmware's single-hart bump allocator. The caller supplies a 4-byte
   aligned arena base. The unaligned cursor used here is a byte count. -/
namespace Zlib

def align4 (used : Nat) : Nat := (used + 3) / 4 * 4

def reserve (cap used bytes : Nat) : Option Nat :=
  let start := align4 used
  if start > cap ∨ bytes > cap - start then none else some (start + bytes)

def heads : Nat := 65536 * 4

theorem reserve_iff (cap used bytes : Nat) :
    reserve cap used bytes = none ↔ cap < align4 used + bytes := by
  dsimp only [reserve]
  split <;> simp <;> omega

theorem any_small_arena (cap used : Nat) (small : cap < heads) :
    reserve cap used heads = none := by
  rw [reserve_iff]
  omega

-- 6 + 0 + 5 * (0 / 65535 + 1) bytes for the preceding stream.
theorem empty_level_one (cap : Nat) :
    reserve cap 11 heads = none ↔ cap < 262156 := by
  rw [reserve_iff]
  rfl

theorem esp32c3_experiment : reserve (80 * 1024) 11 heads = none := by
  apply any_small_arena
  decide

theorem tight : reserve 262156 11 heads = some 262156 := by
  rfl

#print axioms reserve_iff
#print axioms any_small_arena
#print axioms empty_level_one
#print axioms esp32c3_experiment
#print axioms tight

end Zlib
