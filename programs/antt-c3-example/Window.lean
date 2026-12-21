import Stream

namespace Weighted.Window

-- Raw ADC counts per channel, ticks per reading. An upper bound of zero
-- deliberately covers both disabled channels and a stopped timer.
def Within (peak ticks : Word) (s : Reading) : Prop :=
  s.left ≤ peak ∧ s.right ≤ peak ∧ s.ticks ≤ ticks

def worst (peak ticks : Word) : Reading := ⟨peak, peak, ticks⟩

def rate (peak ticks : Word) : Nat := 2 * peak.toNat * ticks.toNat

def budget (initial : Word) : Nat := 2^32 - 1 - initial.toNat

def limit (initial peak ticks : Word) : Option Nat :=
  if rate peak ticks = 0 then none else some (budget initial / rate peak ticks)

def Exact (r : Nat → Registers) (initial : Word) (ss : List Reading) : Prop :=
  (stream r ss initial).map BitVec.toNat =
    some (initial.toNat + (ss.map contribution).sum)

def Safe (r : Nat → Registers) (initial peak ticks : Word) (n : Nat) : Prop :=
  ∀ ss : List Reading, ss.length ≤ n → (∀ s ∈ ss, Within peak ticks s) →
    Exact r initial ss

theorem exact_budget (r : Nat → Registers) (initial : Word) (ss : List Reading) :
    Exact r initial ss ↔ (ss.map contribution).sum ≤ budget initial := by
  have bound := initial.isLt
  have h := exact_iff r ss initial.toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  rw [Exact, h]
  unfold budget
  omega

theorem max_contribution (peak ticks : Word) :
    contribution (worst peak ticks) = rate peak ticks := by
  unfold worst contribution rate
  dsimp
  rw [Nat.two_mul, distribute]

theorem bound_contribution (peak ticks : Word) (s : Reading) (h : Within peak ticks s) :
    contribution s ≤ rate peak ticks := by
  rw [← max_contribution]
  exact Nat.add_le_add (Nat.mul_le_mul h.1 h.2.2) (Nat.mul_le_mul h.2.1 h.2.2)

theorem bound_sum (peak ticks : Word) (ss : List Reading)
    (h : ∀ s ∈ ss, Within peak ticks s) :
    (ss.map contribution).sum ≤ ss.length * rate peak ticks := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih (fun t ht => h t (by simp [ht])))
      (bound_contribution peak ticks s (h s (by simp)))

theorem worst_sum (peak ticks : Word) (n : Nat) :
    ((List.replicate n (worst peak ticks)).map contribution).sum = n * rate peak ticks := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, max_contribution,
        Nat.succ_mul, Nat.add_comm]

theorem safe_iff (r : Nat → Registers) (initial peak ticks : Word) (n : Nat) :
    Safe r initial peak ticks n ↔ n * rate peak ticks ≤ budget initial := by
  constructor
  · intro h
    have witness := h (List.replicate n (worst peak ticks)) (by simp) (by
      intro s hs
      have eq := (List.mem_replicate.mp hs).2
      subst s
      simp [Within, worst])
    rwa [exact_budget, worst_sum] at witness
  · intro ok ss len h
    rw [exact_budget]
    exact Nat.le_trans (bound_sum peak ticks ss h)
      (Nat.le_trans (Nat.mul_le_mul_right _ len) ok)

theorem tight (r : Nat → Registers) (initial peak ticks : Word) (n : Nat) :
    Safe r initial peak ticks n ↔
      match limit initial peak ticks with
      | none => True
      | some k => n ≤ k := by
  rw [safe_iff, limit]
  by_cases zero : rate peak ticks = 0
  · simp [zero]
  · simp only [zero, ↓reduceIte]
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero)).symm

theorem first_overflow (r : Nat → Registers) (initial peak ticks : Word) (k : Nat)
    (atLimit : limit initial peak ticks = some k) :
    Safe r initial peak ticks k ∧
    ¬ Exact r initial (List.replicate (k+1) (worst peak ticks)) := by
  constructor
  · rw [tight, atLimit]
    exact Nat.le_refl _
  · rw [exact_budget, worst_sum, ← safe_iff r, tight, atLimit]
    exact Nat.not_succ_le_self _

-- 12-bit samples at full scale. One tick per sample permits 524416
-- readings. At 1000 ticks the last complete batch contains 524 readings.
theorem adc12 (r : Nat → Registers) :
    Safe r 0 4095 1 524416 ∧
    (¬ Exact r 0 (List.replicate 524417 (worst 4095 1))) ∧
    Safe r 0 4095 1000 524 ∧
    ¬ Exact r 0 (List.replicate 525 (worst 4095 1000)) := by
  have a := first_overflow r 0 4095 1 524416 (by decide)
  exact ⟨a.1, a.2, first_overflow r 0 4095 1000 524 (by decide)⟩

#print axioms exact_budget
#print axioms max_contribution
#print axioms bound_contribution
#print axioms bound_sum
#print axioms worst_sum
#print axioms safe_iff
#print axioms tight
#print axioms first_overflow
#print axioms adc12
end Weighted.Window
