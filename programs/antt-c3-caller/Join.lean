import Exported
import Guard

open RattleCaller ShapeEdges
namespace OrigBridge

-- These are the generated names of std.Nat.ℕ, std.Nat.◌≤◌ and the original
-- subtraction, predecessor, relation and proof. No Lean arithmetic lemma is
-- installed as an interpretation of an AnTT theorem.
abbrev N := Antt.dstd_2e_Nat_2e__2115_
abbrev LEq := Antt.dstd_2e_Nat_2e__25cc__2264__25cc_
noncomputable abbrev minus := Antt.dstd_2e_Nat_2e__25cc__2d__25cc_
noncomputable abbrev predN := Antt.dstd_2e_Nat_2e_pred
abbrev rel := Antt.dcallerbridge_2e_rel

def encode : Nat → N
  | 0 => .dstd_2e_Nat_2e_zero
  | n+1 => .dstd_2e_Nat_2e_suc (encode n)

def value : N → Nat
  | .dstd_2e_Nat_2e_zero => 0
  | .dstd_2e_Nat_2e_suc n => value n + 1

theorem value_encode (n : Nat) : value (encode n) = n := by
  induction n <;> simp_all [value, encode]

theorem encode_value (n : N) : encode (value n) = n := by
  induction n <;> simp_all [value, encode]

theorem order_sound {a b : N} (p : LEq a b) : value a ≤ value b := by
  induction p with
  | dstd_2e_Nat_2e_zero_2d_le _ => exact Nat.zero_le _
  | dstd_2e_Nat_2e_suc_2d_le_2d_suc _ _ _ ih => exact Nat.succ_le_succ ih

theorem order_complete {a b : Nat} (h : a ≤ b) :
    Nonempty (LEq (encode a) (encode b)) := by
  induction a generalizing b with
  | zero => exact ⟨.dstd_2e_Nat_2e_zero_2d_le (encode b)⟩
  | succ a ih =>
    cases b with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ b =>
      obtain ⟨p⟩ := ih (Nat.le_of_succ_le_succ h)
      exact ⟨.dstd_2e_Nat_2e_suc_2d_le_2d_suc _ _ p⟩

theorem value_pred (a : N) : value (predN a) = value a - 1 := by
  cases a <;> rfl

theorem value_minus (a b : N) : value (minus a b) = value a - value b := by
  induction b with
  | dstd_2e_Nat_2e_zero => rfl
  | dstd_2e_Nat_2e_suc b ih =>
    change value (predN (minus a b)) = value a - (value b + 1)
    rw [value_pred, ih, Nat.sub_sub]

def satisfies (row result : W) : Prop :=
  Nonempty (rel (encode row.toNat) (encode result.toNat))

theorem exact_predicate (row result : W) : satisfies row result ↔ result ≤ row := by
  constructor
  · rintro ⟨p⟩
    have h := order_sound p
    rw [value_encode, value_encode] at h
    exact h
  · exact fun h => order_complete (a := result.toNat) (b := row.toNat) h

theorem selected_math (high : Bool) (row : W) :
    (selected high row).toNat = row.toNat - high.toNat := by
  cases high
  · rfl
  · by_cases hz : row = 0#32
    · subst row
      decide
    · have hn : row.toNat ≠ 0 := by
        intro h
        apply hz
        rw [BitVec.toNat_eq]
        exact h
      have one : (1#32 : W) ≤ row := by
        rw [BitVec.le_def]
        change 1 ≤ row.toNat
        omega
      have picked : selected true row = row - 1#32 := by
        unfold selected
        exact ite_eq_left ⟨rfl, hz⟩
      rw [picked, BitVec.toNat_sub_of_le one]
      rfl

-- The exported recursive witness is used even on the high=false path,
-- where the subtrahend is zero and the source proof calls std.Nat.le_refl.
theorem source_bound (high : Bool) (row : W) :
    satisfies row (selected high row) := by
  have e : encode (selected high row).toNat = minus (encode row.toNat) (encode high.toNat) := by
    rw [← encode_value (minus _ _), value_minus, value_encode, value_encode, selected_math]
  unfold satisfies
  rw [e]
  exact ⟨Antt.dstd_2e_Nat_2e_sub_2d_le (encode row.toNat) (encode high.toNat)⟩

theorem source_index (high : Bool) (row : W) (small : row < 2097152) :
    satisfies row (selected high row) ∧ selected high row < 2097152 := by
  have carried := source_bound high row
  have bound := (exact_predicate _ _).mp carried
  rw [BitVec.le_def] at bound
  refine ⟨carried, ?_⟩
  rw [BitVec.lt_def] at small ⊢
  exact Nat.lt_of_le_of_lt bound small

theorem exported_lower_bound (high : Bool) (row result : W) (others : R)
    (h : evaluate code 6 24 (initHelper high row others) = some result) :
    satisfies row result := by
  rw [execute_lower] at h
  rw [← Option.some.inj h]
  exact source_bound high row

theorem exported_caller_bound (same high : Bool) (row result : W) (others : R)
    (h : evaluate code 16 0 (init same high row others) = some result)
    (live : result ≠ 0xffffffff) :
    satisfies row result ∧ result < 2097152 := by
  rw [execute] at h
  split at h
  · rename_i gate
    rw [← Option.some.inj h]
    exact source_index high row gate.2
  · exact (live (Option.some.inj h).symm).elim

theorem exported_loaded (r : R) (m : Mem) (func index ra sp : W)
    (h : run 24 0x4038175e r m = some (.pair func index ra sp)) :
    satisfies (r 10) index ∧ index < 2097152 := by
  obtain ⟨eq, cap⟩ := loaded_edge r m func index ra sp h
  rw [eq]
  exact source_index _ _ cap

-- The earlier capacity check discharges the extra premise of the suffix.
-- words_below and was_loaded_alone are modeled at their ABI boundaries.
theorem exported_guarded (r words alone : R) (m after : Mem) (func index ra sp : W)
    (h : guarded r words alone m after = some (.pair func index ra sp)) :
    satisfies (m (r 12 + 132)) index ∧ index < 2097152 := by
  obtain ⟨eq, cap⟩ := guarded_edge r words alone m after func index ra sp h
  rw [eq]
  exact source_index _ _ cap

-- No unconditional capacity bound on the suffix alone.
theorem exported_parted (r : R) (m : Mem) (func index ra sp : W)
    (h : run 24 0x403812b2 r m = some (.pair func index ra sp)) :
    satisfies (r 8) index ∧ (r 8 < 2097152 → index < 2097152) := by
  rw [parted_edge r m func index ra sp h]
  exact ⟨source_bound _ _, fun cap => (source_index _ _ cap).2⟩

-- The missing guard is observable at the boundary. The high lane alone
-- brings the first excessive input back into range.
theorem parted_capacity (r : R) (m : Mem) (func index ra sp : W)
    (h : run 24 0x403812b2 r m = some (.pair func index ra sp)) :
    index < 2097152 ↔ r 8 < 2097152 ∨ (r 8 = 2097152 ∧ r 9 ≠ 0) := by
  rw [parted_edge r m func index ra sp h, BitVec.lt_def, selected_math,
      BitVec.lt_def, BitVec.toNat_eq]
  change (r 8).toNat - (r 9 != 0).toNat < 2097152 ↔
    (r 8).toNat < 2097152 ∨ ((r 8).toNat = 2097152 ∧ r 9 ≠ 0)
  by_cases z : r 9 = 0#32 <;> simp [z, Bool.toNat] <;> omega

theorem strengthened_disagrees : satisfies 1 1 ∧ ¬ (1 < (1 : W)) := by
  exact ⟨source_bound false 1, by decide⟩

end OrigBridge

-- Check edges in elaborated declaration *bodies*. Looking only at types,
-- strings or #print axioms cannot tell if the imported proof was used.
open Lean OrigBridge in
run_cmd do
  let env ← getEnv
  for (name, dependency) in [
      (``source_bound, ``Antt.dstd_2e_Nat_2e_sub_2d_le),
      (``source_index, ``source_bound),
      (``exported_lower_bound, ``source_bound),
      (``exported_lower_bound, ``RattleCaller.execute_lower),
      (``exported_caller_bound, ``source_index),
      (``exported_caller_bound, ``RattleCaller.execute),
      (``exported_loaded, ``source_index),
      (``exported_loaded, ``ShapeEdges.loaded_edge),
      (``exported_guarded, ``source_index),
      (``exported_guarded, ``ShapeEdges.guarded_edge),
      (``exported_parted, ``source_bound),
      (``exported_parted, ``ShapeEdges.parted_edge)] do
    let some info := env.find? name | throwError "unknown {name}"
    let some body := info.value? true | throwError "missing body for {name}"
    unless body.getUsedConstants.contains dependency do
      throwError "missing proof edge {name} to {dependency}"
  logInfo "Checked source and machine proof references"

#print axioms OrigBridge.value_encode
#print axioms OrigBridge.encode_value
#print axioms OrigBridge.value_pred
#print axioms OrigBridge.value_minus
#print axioms OrigBridge.order_sound
#print axioms OrigBridge.order_complete
#print axioms OrigBridge.exact_predicate
#print axioms OrigBridge.selected_math
#print axioms OrigBridge.source_bound
#print axioms OrigBridge.source_index
#print axioms OrigBridge.exported_lower_bound
#print axioms OrigBridge.exported_caller_bound
#print axioms OrigBridge.exported_loaded
#print axioms OrigBridge.exported_parted
#print axioms OrigBridge.exported_guarded
#print axioms OrigBridge.parted_capacity
#print axioms OrigBridge.strengthened_disagrees
