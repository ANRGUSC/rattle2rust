import Init
namespace Pilot
-- Equivalent ways to implement the arithmetic in the Rattle example checks.
def triple (x : Nat) : Nat := x + x + x + 8
theorem checks (x : Nat) : triple x = x * 3 + 8 := by
  unfold triple
  rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
#print axioms checks
def accumulated (x : Nat) : Nat := 0 + x + x + x + 8
theorem checks_direct (x : Nat) : accumulated x = x * 3 + 8 := by rfl
#print axioms checks_direct
end Pilot
