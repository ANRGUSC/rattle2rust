import Window
import Loop

namespace Weighted.Window
open Weighted.Loop

-- This bound applies at the compiled loop head. The caller supplies a
-- nonempty, stable buffer and the constant registers used for UART output.
theorem loop_safe (m : Memory) (ss : List Reading) (r : Registers) (peak ticks : Word)
    (nonempty : ss ≠ []) (ok : uartConstants r)
    (data : layout m (r 9) (r 26) ss)
    (cap : ∀ s ∈ ss, Within peak ticks s)
    (fits : ss.length * rate peak ticks ≤ budget (r 8)) :
    ((executeLoop m ss.length r).map Prod.fst).map BitVec.toNat =
      some ((r 8).toNat + (ss.map contribution).sum) := by
  let scratch := fun (_ : Nat) => r
  have init : r 8 = BitVec.ofNat 32 (r 8).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [implements_stream m ss r (r 8).toNat scratch nonempty ok init data, ← init]
  exact (safe_iff scratch (r 8) peak ticks ss.length).mpr fits ss (Nat.le_refl _) cap

-- With one extra full-scale reading in a realizable layout, the machine
-- still terminates successfully. Its result necessarily differs from the
-- unbounded integral, regardless of the unrelated registers.
theorem loop_first_overflow (m : Memory) (r : Registers) (peak ticks : Word) (k : Nat)
    (atLimit : limit (r 8) peak ticks = some k) (ok : uartConstants r)
    (data : layout m (r 9) (r 26) (List.replicate (k+1) (worst peak ticks))) :
    let total := (r 8).toNat + (k+1) * rate peak ticks
    ∃ writes, executeLoop m (k+1) r = some (BitVec.ofNat 32 total, writes) ∧
      (BitVec.ofNat 32 total).toNat ≠ total := by
  let ss := List.replicate (k+1) (worst peak ticks)
  have nonempty : ss ≠ [] := by simp [ss, List.replicate_succ]
  have init : r 8 = BitVec.ofNat 32 (r 8).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have run := compiled m ss r (r 8).toNat nonempty ok init data
  have beyond := (first_overflow (fun _ => r) (r 8) peak ticks k atLimit).2
  rw [exact_budget, worst_sum, budget] at beyond
  unfold ss at run
  rw [List.length_replicate, worst_sum] at run
  refine ⟨_, run, ?_⟩
  have lt := (BitVec.ofNat 32 ((r 8).toNat + (k+1) * rate peak ticks)).isLt
  omega

#print axioms loop_safe
#print axioms loop_first_overflow
end Weighted.Window
