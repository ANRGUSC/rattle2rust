import Lean

namespace Energy
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
abbrev W := BitVec 32
abbrev D := BitVec 64
def limit : Nat := 2^64 - 1
def valid (l r t : W) : Prop :=
  l.toNat ≤ 25000 ∧ r.toNat ≤ 25000 ∧ 0 < t.toNat ∧ t.toNat ≤ 1000
instance (l r t : W) : Decidable (valid l r t) := by unfold valid; infer_instance

def amount (l r t : W) : W := (l+r)*t
def contribution (l r t : W) : Nat :=
  if valid l r t then (l.toNat+r.toNat)*t.toNat else 0

def specification (total : Nat) (l r t : W) : Nat :=
  min limit (total + contribution l r t)

def saturate (total : D) (a : W) : D :=
  let extended : BitVec 65 := total.setWidth 65 + a.setWidth 65
  if extended.getLsbD 64 then -1 else extended.setWidth 64

def sourceStep (total : D) (l r t : W) : D :=
  if valid l r t then saturate total (amount l r t) else total

def source : String := include_str "meter.rt"
def recognized : String :=
  "#[total]\npub fn energy_step(total: u64, left: u32, right: u32, millis: u32) -> u64\n    ensures { total ≤ result }\n{\n    if left > 25000 || right > 25000 || millis == 0 || millis > 1000 {\n        total\n    } else {\n        let amount = left.wrapping_add(right).wrapping_mul(millis);\n        total.saturating_add(amount as u64)\n    }\n}\n"
def parse (s : String) : Option (D → W → W → W → D) :=
  if s == recognized then some sourceStep else none

theorem parsed : parse source = some sourceStep := by rfl
theorem exact_source : source.toUTF8 = recognized.toUTF8 := by rfl

theorem bounded_amount (l r t : W) (h : valid l r t) :
    (amount l r t).toNat = (l.toNat + r.toNat) * t.toNat := by
  obtain ⟨hl,hr,ht,ht'⟩ := h
  have addle : l.toNat + r.toNat ≤ 50000 := by omega
  have mulle : (l.toNat+r.toNat)*t.toNat ≤ 50000*1000 := Nat.mul_le_mul addle ht'
  simp only [amount, BitVec.toNat_mul, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (show l.toNat + r.toNat < 2^32 by omega),
      Nat.mod_eq_of_lt (show (l.toNat+r.toNat)*t.toNat < 2^32 by omega)]

-- The RV32 code forms both halves, then applies the all-ones mask on carry out.
def halves (lo hi a : W) : D :=
  let sum := lo+a
  let carry : W := if sum < lo then 1 else 0
  let high := hi+carry
  let over : W := if high < hi then 1 else 0
  let mask := -(carry &&& over)
  (high ||| mask) ++ (sum ||| mask)

theorem guard_correct (l r t : W) :
    (if (25000 : W) < l ∨ (25000 : W) < r ∨
         (t - 1001) < (-1000 : W) then false else true) =
      decide (valid l r t) := by
  have ht := t.isLt
  have eq : (25000 : W) < l ∨ (25000 : W) < r ∨ (t - 1001) < (-1000 : W) ↔ ¬ valid l r t := by
    change 25000 < l.toNat ∨ 25000 < r.toNat ∨ (t - 1001).toNat < 4294966296 ↔ _
    rw [BitVec.toNat_sub]
    change 25000 < l.toNat ∨ 25000 < r.toNat ∨ (4294967296 - 1001 + t.toNat) % 4294967296 < 4294966296 ↔ _
    unfold valid
    omega
  by_cases h : valid l r t
  · have hn : ¬((25000 : W) < l ∨ (25000 : W) < r ∨ (t - 1001) < (-1000 : W)) := fun hc => eq.mp hc h
    rw [if_neg hn]
    simp [h]
  · rw [if_pos (eq.mpr h)]
    simp [h]

theorem sat_correct (total : D) (a : W) :
    (saturate total a).toNat = min limit (total.toNat+a.toNat) := by
  have ht := total.isLt
  have ha := a.isLt
  let ex : BitVec 65 := total.setWidth 65 + a.setWidth 65
  have he : ex.toNat = total.toNat+a.toNat := by
    simp only [ex, BitVec.toNat_add, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (show total.toNat < 2^65 by omega),
        Nat.mod_eq_of_lt (show a.toNat < 2^65 by omega),
        Nat.mod_eq_of_lt (show total.toNat+a.toNat < 2^65 by omega)]
  have upper : ex.getLsbD 64 = decide (2^64 ≤ ex.toNat) := by
    have hx := ex.isLt
    by_cases h : 2^64 ≤ ex.toNat
    · simp only [h, decide_true]
      exact BitVec.getElem_eq_true_of_lt_of_le (x := ex) (k := 64) (by decide) hx h
    · simp only [h, decide_false]
      simpa using (BitVec.toNat_lt_iff_getLsbD_eq_false (x := ex) 64 (by decide)).mp (by omega) 0
  change (if ex.getLsbD 64 then (-1 : D) else ex.setWidth 64).toNat = _
  rw [upper, he]
  by_cases h : 2^64 ≤ total.toNat + a.toNat
  · simp [h, limit, Nat.min_eq_left (show 2^64-1 ≤ total.toNat+a.toNat by omega)]
  · rw [if_neg (by simpa using h), BitVec.toNat_setWidth,
        he, Nat.mod_eq_of_lt (by omega), Nat.min_eq_right (by unfold limit; omega)]

theorem halves_correct (lo hi a : W) :
    halves lo hi a = saturate (hi ++ lo) a := by
  apply BitVec.eq_of_toNat_eq
  rw [sat_correct, BitVec.toNat_append_eq_mul_add]
  have hl := lo.isLt
  have hh := hi.isLt
  have ha := a.isLt
  by_cases c : lo+a < lo
  · have c' : (lo+a).toNat < lo.toNat := c
    rw [BitVec.toNat_add] at c'
    change (lo.toNat + a.toNat) % 4294967296 < lo.toNat at c'
    by_cases o : hi+1 < hi
    · have o' : (hi+1).toNat < hi.toNat := o
      rw [BitVec.toNat_add] at o'
      change (hi.toNat + 1) % 4294967296 < hi.toNat at o'
      have hEq : halves lo hi a = (-1 : D) := by
        unfold halves
        simp only [if_pos c]
        simp only [if_pos o]
        change ((hi+1 ||| (-1 : W)) ++ (lo+a ||| (-1 : W))) = (-1 : D)
        change ((hi+1 ||| BitVec.allOnes 32) ++ (lo+a ||| BitVec.allOnes 32)) = BitVec.allOnes 64
        rw [BitVec.or_allOnes, BitVec.or_allOnes]
        rfl
      rw [hEq]
      change 18446744073709551615 = min 18446744073709551615 (hi.toNat * 4294967296 + lo.toNat + a.toNat)
      omega
    · have o' : ¬(hi+1).toNat < hi.toNat := o
      rw [BitVec.toNat_add] at o'
      change ¬(hi.toNat + 1) % 4294967296 < hi.toNat at o'
      have hEq : halves lo hi a = (hi+1) ++ (lo+a) := by
        unfold halves
        simp only [if_pos c, if_neg o]
        change ((hi+1 ||| (0 : W)) ++ (lo+a ||| (0 : W))) = ((hi+1) ++ (lo+a))
        simp
      rw [hEq, BitVec.toNat_append_eq_mul_add, BitVec.toNat_add, BitVec.toNat_add]
      change ((hi.toNat+1)%4294967296)*4294967296+(lo.toNat+a.toNat)%4294967296 =
        min 18446744073709551615 (hi.toNat * 4294967296 + lo.toNat + a.toNat)
      omega
  · have c' : ¬(lo+a).toNat < lo.toNat := c
    rw [BitVec.toNat_add] at c'
    change ¬(lo.toNat + a.toNat) % 4294967296 < lo.toNat at c'
    have hEq : halves lo hi a = hi ++ (lo+a) := by
      unfold halves
      simp [c]
    rw [hEq, BitVec.toNat_append_eq_mul_add, BitVec.toNat_add]
    change hi.toNat*4294967296+(lo.toNat+a.toNat)%4294967296 =
      min 18446744073709551615 (hi.toNat * 4294967296 + lo.toNat + a.toNat)
    omega

theorem source_correct (total : D) (l r t : W) :
    (sourceStep total l r t).toNat = specification total.toNat l r t := by
  by_cases h : valid l r t
  · simp [sourceStep, specification, contribution, h, sat_correct, bounded_amount l r t h]
  · have ht := total.isLt
    simp [sourceStep, specification, contribution, h, limit, Nat.min_eq_right (show total.toNat ≤ 2^64-1 by omega)]

theorem monotonic (total : D) (l r t : W) :
    total.toNat ≤ (sourceStep total l r t).toNat := by
  rw [source_correct]
  have ht := total.isLt
  unfold specification limit
  omega

structure Reading where
  left : W
  right : W
  millis : W
def step (total : D) (s : Reading) : D := sourceStep total s.left s.right s.millis
def value (s : Reading) : Nat := contribution s.left s.right s.millis

theorem min_add (x y : Nat) : min limit (min limit x+y) = min limit (x+y) := by
  unfold limit
  omega

theorem stream (total : D) (xs : List Reading) :
    (xs.foldl step total).toNat = min limit (total.toNat + (xs.map value).sum) := by
  induction xs generalizing total with
  | nil => have h := total.isLt; simp [limit, Nat.min_eq_right (show total.toNat ≤ 2^64-1 by omega)]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, step, source_correct, specification, value]
    rw [min_add, Nat.add_assoc]

theorem exact_until_limit (total : D) (xs : List Reading)
    (h : total.toNat+(xs.map value).sum ≤ limit) :
    (xs.foldl step total).toNat = total.toNat+(xs.map value).sum := by
  rw [stream, Nat.min_eq_right h]

#print axioms parsed
#print axioms exact_source
#print axioms bounded_amount
#print axioms guard_correct
#print axioms halves_correct
#print axioms source_correct
#print axioms monotonic
#print axioms stream
#print axioms exact_until_limit
end Energy
