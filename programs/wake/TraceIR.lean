import Source
import Common

namespace Wake

theorem classify (r : Nat) (hr : r < 4294967296) :
    (r + 4294967294) % 4294967296 < 5 ↔ 2 ≤ r ∧ r ≤ 6 := by
  by_cases h : r < 2
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem timerTrace (n r pad : Nat) (hn : n < 2147483647) (hr : r < 4294967296) :
    llvmTimerWakeUp n r pad = some (n+1, common n r ++ timer) := by
  by_cases lo : r < 2 <;> by_cases hi : r ≤ 6 <;>
    simp [llvmTimerWakeUp,reply,hn,classify r hr,common,reason,timer,lo,hi,
      show (2 ≤ r) = (¬ r < 2) by simp] <;> try rfl

theorem externalTrace (n r pad : Nat) (hn : n < 2147483647) (hr : r < 4294967296) :
    llvmExternalWakeUp n r pad = some (n+1, common n r ++ external) := by
  by_cases lo : r < 2 <;> by_cases hi : r ≤ 6 <;>
    simp [llvmExternalWakeUp,reply,hn,classify r hr,common,reason,external,lo,hi,
      show (2 ≤ r) = (¬ r < 2) by simp] <;> try rfl

theorem touchTrace (n r pad : Nat) (hn : n < 2147483647) (hr : r < 4294967296) :
    llvmTouchWakeUp n r pad = some (n+1, common n r ++ touch pad) := by
  by_cases lo : r < 2 <;> by_cases hi : r ≤ 6 <;> by_cases lp : pad < 15 <;>
    simp [llvmTouchWakeUp,reply,hn,classify r hr,common,reason,touch,lo,hi,lp,
      show (2 ≤ r) = (¬ r < 2) by simp] <;> try rfl

#print axioms touchTrace
end Wake
