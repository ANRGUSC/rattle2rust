import Returns

/-! At a non-stale table, follow the linked lookup through its first
    bucket check. All steps use the same packed instruction bytes. -/
open RattleCaller
namespace ShapeEdges
open CPU
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable (r : R) (m : Mem) (n : Nat)

local macro "decode_step" : tactic => `(tactic| (rw [CPU.run]; unfold CPU.step; dsimp only; rfl))
@[local simp] private theorem at14e4 : CPU.run (n+1) ⟨0x403814e4, r, m⟩ =
    CPU.run n ⟨0x403814e8, upd r 6 (m (r 11 + 4)), m⟩ := by decode_step
@[local simp] private theorem at14e8 : CPU.run (n+1) ⟨0x403814e8, r, m⟩ =
    CPU.run n ⟨0x403814ec, upd r 16 ((m ((r 11 + 8) &&& 0xfffffffc) >>> ((r 11 + 8).toNat % 4 * 8)) &&& 255), m⟩ := by decode_step
@[local simp] private theorem at14ec : CPU.run (n+1) ⟨0x403814ec, r, m⟩ =
    CPU.run n ⟨0x403814f0, upd r 5 (m (r 11 + 12)), m⟩ := by decode_step
@[local simp] private theorem at14f0 : CPU.run (n+1) ⟨0x403814f0, r, m⟩ =
    CPU.run n ⟨0x403814f4, upd r 17 (m (r 11 + 16)), m⟩ := by decode_step
@[local simp] private theorem at14f4 : CPU.run (n+1) ⟨0x403814f4, r, m⟩ =
    CPU.run n ⟨0x403814f8, upd r 7 (r 13 &&& 1), m⟩ := by decode_step
@[local simp] private theorem at14f8 : CPU.run (n+1) ⟨0x403814f8, r, m⟩ =
    CPU.run n ⟨0x403814fc, upd r 12 (0x9e378000), m⟩ := by decode_step
@[local simp] private theorem at14fc : CPU.run (n+1) ⟨0x403814fc, r, m⟩ =
    CPU.run n ⟨0x40381500, upd r 13 (m (r 25 + 1416)), m⟩ := by decode_step
@[local simp] private theorem at1500 : CPU.run (n+1) ⟨0x40381500, r, m⟩ =
    CPU.run n ⟨0x40381504, upd r 30 (r 7 + 4294967295), m⟩ := by decode_step
@[local simp] private theorem at1504 : CPU.run (n+1) ⟨0x40381504, r, m⟩ =
    CPU.run n ⟨0x40381508, upd r 12 (r 12 + 4294965681), m⟩ := by decode_step
@[local simp] private theorem at1508 : CPU.run (n+1) ⟨0x40381508, r, m⟩ =
    CPU.run n ⟨0x4038150c, upd r 8 (r 6 <<< 15), m⟩ := by decode_step
@[local simp] private theorem at150c : CPU.run (n+1) ⟨0x4038150c, r, m⟩ =
    CPU.run n ⟨0x40381510, upd r 9 (r 6 >>> 17), m⟩ := by decode_step
@[local simp] private theorem at1510 : CPU.run (n+1) ⟨0x40381510, r, m⟩ =
    CPU.run n ⟨0x40381514, upd r 19 (r 5 <<< 17), m⟩ := by decode_step
@[local simp] private theorem at1514 : CPU.run (n+1) ⟨0x40381514, r, m⟩ =
    CPU.run n ⟨0x40381518, upd r 14 (r 5 >>> 15), m⟩ := by decode_step
@[local simp] private theorem at1518 : CPU.run (n+1) ⟨0x40381518, r, m⟩ =
    CPU.run n ⟨0x4038151c, upd r 15 (r 16 <<< 31), m⟩ := by decode_step
@[local simp] private theorem at151c : CPU.run (n+1) ⟨0x4038151c, r, m⟩ =
    CPU.run n ⟨0x40381520, upd r 20 (BitVec.sshiftRight (r 17) 31), m⟩ := by decode_step
@[local simp] private theorem at1520 : CPU.run (n+1) ⟨0x40381520, r, m⟩ =
    CPU.run n ⟨0x40381524, upd r 21 (r 13 + 4294967295), m⟩ := by decode_step
@[local simp] private theorem at1524 : CPU.run (n+1) ⟨0x40381524, r, m⟩ =
    CPU.run n ⟨0x40381528, upd r 9 (r 30 &&& r 9), m⟩ := by decode_step
@[local simp] private theorem at1528 : CPU.run (n+1) ⟨0x40381528, r, m⟩ =
    CPU.run n ⟨0x4038152c, upd r 8 (r 30 &&& r 8), m⟩ := by decode_step
@[local simp] private theorem at152c : CPU.run (n+1) ⟨0x4038152c, r, m⟩ =
    CPU.run n ⟨0x4038152e, upd r 15 (BitVec.sshiftRight (r 15) 31), m⟩ := by decode_step
@[local simp] private theorem at152e : CPU.run (n+1) ⟨0x4038152e, r, m⟩ =
    CPU.run n ⟨0x40381530, upd r 8 (r 8 + 1), m⟩ := by decode_step
@[local simp] private theorem at1530 : CPU.run (n+1) ⟨0x40381530, r, m⟩ =
    CPU.run n ⟨0x40381532, upd r 14 (r 14 &&& r 15), m⟩ := by decode_step
@[local simp] private theorem at1532 : CPU.run (n+1) ⟨0x40381532, r, m⟩ =
    CPU.run n ⟨0x40381536, upd r 15 (r 15 &&& r 19), m⟩ := by decode_step
@[local simp] private theorem at1536 : CPU.run (n+1) ⟨0x40381536, r, m⟩ =
    CPU.run n ⟨0x4038153a, upd r 9 (r 9 ^^^ r 17), m⟩ := by decode_step
@[local simp] private theorem at153a : CPU.run (n+1) ⟨0x4038153a, r, m⟩ =
    CPU.run n ⟨0x4038153e, upd r 13 (r 8 * r 12), m⟩ := by decode_step
@[local simp] private theorem at153e : CPU.run (n+1) ⟨0x4038153e, r, m⟩ =
    CPU.run n ⟨0x40381542, upd r 8 (BitVec.ofNat 32 ((r 8).toNat * (r 12).toNat / 4294967296)), m⟩ := by decode_step
@[local simp] private theorem at1542 : CPU.run (n+1) ⟨0x40381542, r, m⟩ =
    CPU.run n ⟨0x40381546, upd r 19 (r 9 ^^^ r 15), m⟩ := by decode_step
@[local simp] private theorem at1546 : CPU.run (n+1) ⟨0x40381546, r, m⟩ =
    CPU.run n ⟨0x4038154a, upd r 30 (r 20 ^^^ r 14), m⟩ := by decode_step
@[local simp] private theorem at154a : CPU.run (n+1) ⟨0x4038154a, r, m⟩ =
    CPU.run n ⟨0x4038154e, upd r 9 (r 8 <<< 3), m⟩ := by decode_step
@[local simp] private theorem at154e : CPU.run (n+1) ⟨0x4038154e, r, m⟩ =
    CPU.run n ⟨0x40381552, upd r 14 (r 13 >>> 29), m⟩ := by decode_step
@[local simp] private theorem at1552 : CPU.run (n+1) ⟨0x40381552, r, m⟩ =
    CPU.run n ⟨0x40381556, upd r 15 (r 8 >>> 29), m⟩ := by decode_step
@[local simp] private theorem at1556 : CPU.run (n+1) ⟨0x40381556, r, m⟩ =
    CPU.run n ⟨0x4038155a, upd r 13 (r 19 ^^^ r 13), m⟩ := by decode_step
@[local simp] private theorem at155a : CPU.run (n+1) ⟨0x4038155a, r, m⟩ =
    CPU.run n ⟨0x4038155e, upd r 8 (r 30 ^^^ r 8), m⟩ := by decode_step
@[local simp] private theorem at155e : CPU.run (n+1) ⟨0x4038155e, r, m⟩ =
    CPU.run n ⟨0x40381560, upd r 14 (r 14 ||| r 9), m⟩ := by decode_step
@[local simp] private theorem at1560 : CPU.run (n+1) ⟨0x40381560, r, m⟩ =
    CPU.run n ⟨0x40381562, upd r 15 (r 15 ^^^ r 8), m⟩ := by decode_step
@[local simp] private theorem at1562 : CPU.run (n+1) ⟨0x40381562, r, m⟩ =
    CPU.run n ⟨0x40381564, upd r 13 (r 13 ^^^ r 14), m⟩ := by decode_step
@[local simp] private theorem at1564 : CPU.run (n+1) ⟨0x40381564, r, m⟩ =
    CPU.run n ⟨0x40381568, upd r 14 (r 15 ^^^ r 28), m⟩ := by decode_step
@[local simp] private theorem at1568 : CPU.run (n+1) ⟨0x40381568, r, m⟩ =
    CPU.run n ⟨0x4038156c, upd r 15 (r 13 * r 12), m⟩ := by decode_step
@[local simp] private theorem at156c : CPU.run (n+1) ⟨0x4038156c, r, m⟩ =
    CPU.run n ⟨0x40381570, upd r 12 (BitVec.ofNat 32 ((r 13).toNat * (r 12).toNat / 4294967296)), m⟩ := by decode_step
@[local simp] private theorem at1570 : CPU.run (n+1) ⟨0x40381570, r, m⟩ =
    CPU.run n ⟨0x40381572, upd r 12 (r 12 <<< 3), m⟩ := by decode_step
@[local simp] private theorem at1572 : CPU.run (n+1) ⟨0x40381572, r, m⟩ =
    CPU.run n ⟨0x40381576, upd r 13 (r 15 >>> 29), m⟩ := by decode_step
@[local simp] private theorem at1576 : CPU.run (n+1) ⟨0x40381576, r, m⟩ =
    CPU.run n ⟨0x40381578, upd r 14 (r 14 ^^^ r 15), m⟩ := by decode_step
@[local simp] private theorem at1578 : CPU.run (n+1) ⟨0x40381578, r, m⟩ =
    CPU.run n ⟨0x4038157a, upd r 12 (r 12 ||| r 13), m⟩ := by decode_step
@[local simp] private theorem at157a : CPU.run (n+1) ⟨0x4038157a, r, m⟩ =
    CPU.run n ⟨0x4038157e, upd r 24 (r 14 ^^^ r 12), m⟩ := by decode_step
@[local simp] private theorem at157e : CPU.run (n+1) ⟨0x4038157e, r, m⟩ =
    CPU.run n ⟨0x40381582, upd r 13 (r 21 &&& r 24), m⟩ := by decode_step
@[local simp] private theorem at1582 : CPU.run (n+1) ⟨0x40381582, r, m⟩ =
    CPU.run n ⟨0x40381586, upd r 12 (0 + 63), m⟩ := by decode_step
@[local simp] private theorem at1586 : CPU.run (n+1) ⟨0x40381586, r, m⟩ =
    CPU.run n ⟨if decide (r 12 < r 13) then 0x403817ba else 0x4038158a, r, m⟩ := by decode_step
@[local simp] private theorem at158a : CPU.run (n+1) ⟨0x4038158a, r, m⟩ =
    CPU.run n ⟨0x4038158e, upd r 12 (r 28 ^^^ r 29), m⟩ := by decode_step
@[local simp] private theorem at158e : CPU.run (n+1) ⟨0x4038158e, r, m⟩ =
    CPU.run n ⟨0x40381592, upd r 14 (r 31 ^^^ r 18), m⟩ := by decode_step
@[local simp] private theorem at1592 : CPU.run (n+1) ⟨0x40381592, r, m⟩ =
    CPU.run n ⟨0x40381596, upd r 15 (m (r 25 + 1424)), m⟩ := by decode_step
@[local simp] private theorem at1596 : CPU.run (n+1) ⟨0x40381596, r, m⟩ =
    CPU.run n ⟨0x40381598, upd r 13 (r 13 <<< 2), m⟩ := by decode_step
@[local simp] private theorem at1598 : CPU.run (n+1) ⟨0x40381598, r, m⟩ =
    CPU.run n ⟨0x4038159a, upd r 12 (r 12 ||| r 14), m⟩ := by decode_step
@[local simp] private theorem at159a : CPU.run (n+1) ⟨0x4038159a, r, m⟩ =
    CPU.run n ⟨0x4038159c, upd r 13 (r 13 + r 25), m⟩ := by decode_step
@[local simp] private theorem at159c : CPU.run (n+1) ⟨0x4038159c, r, m⟩ =
    CPU.run n ⟨0x403815a0, upd r 12 (if 0 < r 12 then 1 else 0), m⟩ := by decode_step
@[local simp] private theorem at15a0 : CPU.run (n+1) ⟨0x403815a0, r, m⟩ =
    CPU.run n ⟨0x403815a4, upd r 8 (m (r 13 + 1152)), m⟩ := by decode_step
@[local simp] private theorem at15a4 : CPU.run (n+1) ⟨0x403815a4, r, m⟩ =
    CPU.run n ⟨0x403815a6, upd r 12 (r 12 + 4294967295), m⟩ := by decode_step
@[local simp] private theorem at15a6 : CPU.run (n+1) ⟨0x403815a6, r, m⟩ =
    CPU.run n ⟨0x403815aa, upd r 13 (r 12 &&& r 15), m⟩ := by decode_step
@[local simp] private theorem at15aa : CPU.run (n+1) ⟨0x403815aa, r, m⟩ =
    CPU.run n ⟨0x403815ae, upd r 9 (0x200000), m⟩ := by decode_step
@[local simp] private theorem at15ae : CPU.run (n+1) ⟨0x403815ae, r, m⟩ =
    CPU.run n ⟨0x403815b0, upd r 9 (r 9 + 4294967295), m⟩ := by decode_step
@[local simp] private theorem at15b0 : CPU.run (n+1) ⟨0x403815b0, r, m⟩ =
    CPU.run n ⟨0x403815b4, upd r 15 (r 8 &&& r 9), m⟩ := by decode_step
@[local simp] private theorem at15b4 : CPU.run (n+1) ⟨0x403815b4, r, m⟩ =
    CPU.run n ⟨if decide (r 15 ≤ r 13) then 0x40381714 else 0x403815b8, r, m⟩ := by decode_step

/-- Capacity field minus one, as computed by the ADDI at 0x40381520. -/
def bucketMask (p : W) := m (p + 1416) + 0xffffffff

theorem bucket_size (p : W) :
    bucketMask m p ≤ 63 ↔ 1 ≤ m (p + 1416) ∧ m (p + 1416) ≤ 64 := by
  unfold bucketMask
  rw [BitVec.le_def, BitVec.toNat_add, BitVec.le_def, BitVec.le_def]
  change ((m (p+1416)).toNat + 4294967295) % 4294967296 ≤ 63 ↔
    1 ≤ (m (p+1416)).toNat ∧ (m (p+1416)).toNat ≤ 64
  have bound := (m (p+1416)).isLt
  omega

private theorem hashSetup :
    ∃ s, (∀ k, CPU.run (k+16) ⟨0x403814e4, r, m⟩ =
      CPU.run k ⟨0x40381524, s, m⟩) ∧
      s 2 = r 2 ∧ s 25 = r 25 ∧ s 21 = bucketMask m (r 25) ∧
      versionRegs s = versionRegs r := by
  simp [upd]
  exact ⟨_, fun _ => rfl, rfl, rfl, rfl, rfl⟩

private theorem mix :
    ∃ s, (∀ k, CPU.run (k+27) ⟨0x40381524, r, m⟩ =
      CPU.run k ⟨0x4038157e, s, m⟩) ∧
      s 2 = r 2 ∧ s 25 = r 25 ∧ s 21 = r 21 ∧ versionRegs s = versionRegs r := by
  simp [upd]
  exact ⟨_, fun _ => rfl, rfl, rfl, rfl, rfl⟩

private theorem masked (x y : W) : x &&& y ≤ x := by
  rw [BitVec.le_def, BitVec.toNat_and]
  exact Nat.and_le_left

private theorem bounded (small : r 21 ≤ 63) :
    ∃ s, (∀ k, CPU.run (k+3) ⟨0x4038157e, r, m⟩ =
      CPU.run k ⟨0x4038158a, s, m⟩) ∧
      s 2 = r 2 ∧ s 25 = r 25 ∧ s 13 ≤ r 21 ∧ versionRegs s = versionRegs r := by
  have ok : ¬63#32 < r 21 &&& r 24 := by
    rw [BitVec.lt_def]
    exact Nat.not_lt_of_ge (Nat.le_trans (masked (r 21) (r 24)) small)
  simp [upd, ok]
  exact ⟨_, fun _ => rfl, rfl, rfl, masked _ _, rfl⟩

/-- Low 21 bits encode the bucket head. -/
def head (base i : W) := m ((i <<< 2) + base + 1152) &&& 0x1fffff

private def compareWords (v : W × W × W × W) (z : W) :=
  let (a, b, x, y) := v
  if a = b ∧ x = y then z else 0

private theorem equalWords (a b x y z : W) :
    (((if 0 < ((a ^^^ b) ||| (x ^^^ y)) then 1 else 0) + 0xffffffff) &&& z) =
      compareWords (a, b, x, y) z := by
  dsimp only [compareWords]
  have pos (w : W) : 0 < w ↔ w ≠ 0#32 := by
    rw [BitVec.lt_def, Ne, ← BitVec.toNat_inj]
    exact Nat.pos_iff_ne_zero
  have neq : 0 < ((a ^^^ b) ||| (x ^^^ y)) ↔ ¬ (a = b ∧ x = y) := by
    rw [pos, Ne, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]
  by_cases same : a = b ∧ x = y
  · rw [ite_eq_right (fun positive => (neq.mp positive) same), ite_eq_left same]
    exact BitVec.allOnes_and
  · rw [ite_eq_left (neq.mpr same), ite_eq_right same]
    exact BitVec.zero_and

/-- Only for matching 64-bit versions does the table's lower bound apply. -/
def cutoff (p : W) :=
  let base := m (p + 20)
  if version m p = version m (base + 1408) then m (base + 1424) else 0

private theorem versionEq (a b x y : W) :
    (a = b ∧ x = y) ↔ x.toNat * 4294967296 + a.toNat =
      y.toNat * 4294967296 + b.toNat := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := x) (y := y)]
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem compareCutoff (p : W) :
    compareWords (versionWords m p) (m (m (p+20)+1424)) = cutoff m p := by
  simp [compareWords, versionWords, versionEq, cutoff, version, BitVec.add_assoc]

private def threshold := (r 12 + 0xffffffff) &&& r 15

private theorem loadBucket :
    ∃ s, (∀ k, CPU.run (k+8) ⟨0x4038158a, r, m⟩ =
      CPU.run k ⟨0x403815a4, s, m⟩) ∧ s 2 = r 2 ∧
      s 8 &&& 0x1fffff = head m (r 25) (r 13) ∧
      threshold s = compareWords (versionRegs r) (m (r 25 + 1424)) := by
  simp [upd]
  exact ⟨_, fun _ => rfl, rfl, rfl, equalWords (r 28) (r 29) (r 31) (r 18) _⟩

private theorem checkHead :
    ∃ s, (∀ k, CPU.run (k+6) ⟨0x403815a4, r, m⟩ =
      CPU.run k ⟨if r 8 &&& 0x1fffff ≤ threshold r then 0x40381714 else 0x403815b8,
        s, m⟩) ∧ s 2 = r 2 ∧ s 15 = r 8 &&& 0x1fffff ∧ s 13 = threshold r := by
  simp [upd, threshold]
  exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩

/-- The concrete hash may depend on every address field. Bounding
    the mask suffices to prove the index stays in the 64-slot array. -/
private theorem bucket (small : bucketMask m (r 25) ≤ 63) :
    ∃ s, (∀ k, CPU.run (k+46) ⟨0x403814e4, r, m⟩ =
      CPU.run k ⟨0x4038158a, s, m⟩) ∧
      s 2 = r 2 ∧ s 25 = r 25 ∧ s 13 ≤ bucketMask m (r 25) ∧
      versionRegs s = versionRegs r := by
  obtain ⟨a, start, sp, base, mask, v⟩ := hashSetup r m
  obtain ⟨b, hashing, sp', base', mask', v'⟩ := mix a m
  have size := mask'.trans mask
  obtain ⟨c, index, sp'', base'', within, v''⟩ := bounded b m (size.symm ▸ small)
  refine ⟨c, fun k => ?_, sp''.trans (sp'.trans sp), base''.trans (base'.trans base),
    ?_, v''.trans (v'.trans v)⟩
  · rw [show k+46 = k+3+27+16 from rfl, start, hashing, index]
  · rw [← size]
    exact within

/-- Run all the way through the first bucket decision. The comparison
    is exact, even for a nonzero head and a nonzero version cutoff. -/
theorem alone_selected (valid : tableFrame r m (r 11) ≠ 0xffffffff)
    (fresh : version (tableFrame r m) (r 10) ≤
      version (tableFrame r m) (tableFrame r m (r 10 + 20) + 1408))
    (small : bucketMask (tableFrame r m) (tableFrame r m (r 10 + 20)) ≤ 63) :
    ∃ fuel s t, (fuel = 72 ∨ fuel = 73) ∧ CPU.run fuel ⟨0x40381494, r, m⟩ =
      some ⟨0x4038158a, s, tableFrame r m⟩ ∧
      s 25 = tableFrame r m (r 10 + 20) ∧ s 13 ≤ bucketMask (tableFrame r m) (s 25) ∧
      CPU.run (14+fuel) ⟨0x40381494, r, m⟩ =
        some ⟨if t 15 ≤ t 13 then 0x40381714 else 0x403815b8, t, tableFrame r m⟩ ∧
      t 15 = head (tableFrame r m) (s 25) (s 13) ∧ t 15 < 2097152 ∧
      t 13 = cutoff (tableFrame r m) (r 10) ∧
      (t 15 ≤ t 13 → (CPU.run (31+fuel) ⟨0x40381494, r, m⟩).map exitState =
        some (target (r 1) 0, 0, saved r, tableFrame r m)) := by
  obtain ⟨n, a, prologue, sp, base, v, steps⟩ := table_lookup r m valid fresh
  obtain ⟨s, hash, sp', base', bound, v'⟩ := bucket a (tableFrame r m) (base.symm ▸ small)
  obtain ⟨b, load, sp'', value, lower⟩ := loadBucket s (tableFrame r m)
  obtain ⟨t, gate, spFinal, hd, lim⟩ := checkHead b (tableFrame r m)
  rw [v', v, base', base, compareCutoff] at lower
  refine ⟨46+n, s, t, by omega, ?_, base'.trans base, ?_, ?_, hd.trans value, ?_,
    lim.trans lower, fun stop => ?_⟩
  · rw [prologue, hash 0]
    rfl
  · rw [base']
    exact bound
  · rw [← Nat.add_assoc, prologue, hash, load 6, gate 0, hd, lim]
    rfl
  · rw [hd, BitVec.lt_def, BitVec.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  · rw [hd, lim] at stop
    rw [← Nat.add_assoc, prologue, hash, load 23, gate 17, ite_eq_left stop]
    exact table_return r m t (spFinal.trans (sp''.trans (sp'.trans sp)))

#print axioms bucket_size
#print axioms alone_selected

/-- Every active bucket is at or below the applicable cutoff. -/
def excluded (walk : W) :=
  let base := m (walk + 20)
  bucketMask m base ≤ 63 ∧ ∀ i, i ≤ bucketMask m base → head m base i ≤ cutoff m walk

theorem alone_excluded (valid : tableFrame r m (r 11) ≠ 0xffffffff)
    (miss : excluded (tableFrame r m) (r 10)) :
    ∃ fuel, (CPU.run fuel ⟨0x40381494, r, m⟩).map exitState =
          some (target (r 1) 0, 0, saved r, tableFrame r m) := by
  rcases Nat.lt_or_ge (version (tableFrame r m) (tableFrame r m (r 10 + 20) + 1408))
    (version (tableFrame r m) (r 10)) with old | fresh
  · exact ⟨43, alone_stale r m valid old⟩
  obtain ⟨fuel, s, t, _, _, base, index, _, hd, _, lower, finish⟩ :=
    alone_selected r m valid fresh miss.1
  refine ⟨31+fuel, finish ?_⟩
  rw [hd, lower, base]
  rw [base] at index
  exact miss.2 _ index

def emptyTable (p : W) :=
  bucketMask m p ≤ 63 ∧ ∀ i, i ≤ bucketMask m p → head m p i = 0

theorem empty_excluded (p : W) (empty : emptyTable m (m (p + 20))) : excluded m p := by
  refine ⟨empty.1, fun i hi => ?_⟩
  rw [empty.2 i hi]
  exact Nat.zero_le _

theorem alone_empty (valid : tableFrame r m (r 11) ≠ 0xffffffff)
    (empty : emptyTable (tableFrame r m) (tableFrame r m (r 10 + 20))) :
    ∃ fuel, (CPU.run fuel ⟨0x40381494, r, m⟩).map exitState =
          some (target (r 1) 0, 0, saved r, tableFrame r m) :=
  alone_excluded r m valid (empty_excluded _ _ empty)

#print axioms alone_excluded
#print axioms alone_empty
end ShapeEdges
