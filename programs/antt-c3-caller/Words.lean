import Returns
open RattleCaller
namespace ShapeEdges.Count
open CPU
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- Only these registers control the loop counter, capacity and return.
-- The body can take either side of each data-dependent comparison.
structure Live where
  ra : W
  sp : W
  a : W
  b : W
  c : W
  d : W
  count : W
  row : W
  left : W
  last : W
  distance : W

def live (s : R) : Live :=
  ⟨s 1, s 2, s 24, s 25, s 26, s 27, s 10, s 17, s 11, s 16, s 5 + s 14⟩

structure Valid (r : R) (k : Nat) (s : Live) : Prop where
  ra : s.ra = r 1
  sp : s.sp = r 2 + 0xffffffe0
  a : s.a = r 24
  b : s.b = r 25
  c : s.c = r 26
  d : s.d = r 27
  count : s.count.toNat + k = (r 11).toNat
  row : s.row = r 11
  left : s.left.toNat = k
  last : s.last = 15
  distance : s.distance = BitVec.ofNat 32 (k*80)

def returns (r : R) (m : Mem) (pc : Nat) (s : R) : Prop :=
  ∃ fuel v, (CPU.run fuel ⟨pc, s, wordsFrame r m⟩).map exitState =
    some (target (r 1) 0, v, saved r, wordsFrame r m) ∧ v ≤ r 11

def Safe (r : R) (m : Mem) (k p : Nat) : Prop :=
  ∀ s, Valid r k (live s) → returns r m p s

private def observe (s : State) := (s.pc, live s.r, s.m)

-- A checked instruction preserves the list of live fields and RAM.
-- The choice of successor depends on its actual condition.
private theorem follow {r : R} {m : Mem} {k p q t : Nat}
    (yes : Safe r m k q) (no : Safe r m k t)
    (checked : ∀ (s : R) (mem : Mem), ∃ b : Bool,
      (CPU.step ⟨p, s, mem⟩).map observe = some (if b then q else t, live s, mem)) :
    Safe r m k p := by
  intro s valid
  obtain ⟨b, cond⟩ := checked s (wordsFrame r m)
  cases actual : CPU.step ⟨p, s, wordsFrame r m⟩ with
  | none => simp [actual] at cond
  | some f =>
    obtain ⟨dest, regs, ram⟩ := f
    rw [actual, Option.map_some, Option.some.injEq] at cond
    obtain ⟨pc, same, memory⟩ := Prod.mk.inj cond |>.imp_right Prod.mk.inj
    dsimp only at pc same memory
    subst ram dest
    have safe : Safe r m k (if b then q else t) := by cases b <;> assumption
    obtain ⟨n, v, out, bound⟩ := safe regs (same.symm ▸ valid)
    refine ⟨n+1, v, ?_, bound⟩
    rw [CPU.run, actual]
    exact out

private theorem body {r : R} {m : Mem} {k : Nat}
    (finish : Safe r m k 0x403801c0) (again : Safe r m k 0x403801ac) :
    Safe r m k 0x4038011e := by
  have at01aa : Safe r m k 0x403801aa :=
    follow finish again (fun s mem => ⟨(s 12 == 0) == false, by unfold CPU.step; dsimp only; rfl⟩)
  have at01a8 : Safe r m k 0x403801a8 :=
    follow at01aa at01aa (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at01a6 : Safe r m k 0x403801a6 :=
    follow at01a8 at01a8 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at01a2 : Safe r m k 0x403801a2 :=
    follow at01a6 at01a6 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at019e : Safe r m k 0x4038019e :=
    follow at01a2 at01a2 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at019c : Safe r m k 0x4038019c :=
    follow at019e at019e (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0198 : Safe r m k 0x40380198 :=
    follow at019c at019c (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0194 : Safe r m k 0x40380194 :=
    follow at0198 at0198 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0190 : Safe r m k 0x40380190 :=
    follow at0194 at0194 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at018e : Safe r m k 0x4038018e :=
    follow finish at0190 (fun s mem => ⟨(s 15 == 0) == false, by unfold CPU.step; dsimp only; rfl⟩)
  have at018a : Safe r m k 0x4038018a :=
    follow at018e at018e (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0188 : Safe r m k 0x40380188 :=
    follow finish finish (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0184 : Safe r m k 0x40380184 :=
    follow at0190 at0188 (fun s mem => ⟨s 31 == s 19, by unfold CPU.step; dsimp only; rfl⟩)
  have at0180 : Safe r m k 0x40380180 :=
    follow finish at0184 (fun s mem => ⟨s 18 != s 20, by unfold CPU.step; dsimp only; rfl⟩)
  have at017e : Safe r m k 0x4038017e :=
    follow finish at0180 (fun s mem => ⟨(s 15 == 0) == true, by unfold CPU.step; dsimp only; rfl⟩)
  have at017a : Safe r m k 0x4038017a :=
    follow at017e at017e (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0178 : Safe r m k 0x40380178 :=
    follow at018a at017a (fun s mem => ⟨(s 15 == 0) == true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0174 : Safe r m k 0x40380174 :=
    follow at0178 at0178 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0170 : Safe r m k 0x40380170 :=
    follow finish at0174 (fun s mem => ⟨s 15 != s 8, by unfold CPU.step; dsimp only; rfl⟩)
  have at016c : Safe r m k 0x4038016c :=
    follow at0170 at0170 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at016a : Safe r m k 0x4038016a :=
    follow at016c at016c (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0168 : Safe r m k 0x40380168 :=
    follow finish at016a (fun s mem => ⟨(s 15 == 0) == false, by unfold CPU.step; dsimp only; rfl⟩)
  have at0166 : Safe r m k 0x40380166 :=
    follow finish finish (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0164 : Safe r m k 0x40380164 :=
    follow at0174 at0166 (fun s mem => ⟨(s 15 == 0) == false, by unfold CPU.step; dsimp only; rfl⟩)
  have at0160 : Safe r m k 0x40380160 :=
    follow at0168 at0164 (fun s mem => ⟨s 9 != s 7, by unfold CPU.step; dsimp only; rfl⟩)
  have at015e : Safe r m k 0x4038015e :=
    follow at0160 at0160 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at015a : Safe r m k 0x4038015a :=
    follow at015e at015e (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0156 : Safe r m k 0x40380156 :=
    follow at015a at015a (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0152 : Safe r m k 0x40380152 :=
    follow at0156 at0156 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at014e : Safe r m k 0x4038014e :=
    follow at0152 at0152 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at014a : Safe r m k 0x4038014a :=
    follow at014e at014e (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0146 : Safe r m k 0x40380146 :=
    follow at014a at014a (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0142 : Safe r m k 0x40380142 :=
    follow at0146 at0146 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at013e : Safe r m k 0x4038013e :=
    follow at0142 at0142 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at013a : Safe r m k 0x4038013a :=
    follow at013e at013e (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0138 : Safe r m k 0x40380138 :=
    follow at013a at013a (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0134 : Safe r m k 0x40380134 :=
    follow finish at0138 (fun s mem => ⟨s 12 != s 6, by unfold CPU.step; dsimp only; rfl⟩)
  have at0130 : Safe r m k 0x40380130 :=
    follow at0134 at0134 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at012c : Safe r m k 0x4038012c :=
    follow finish at0130 (fun s mem => ⟨s 12 != s 28, by unfold CPU.step; dsimp only; rfl⟩)
  have at0128 : Safe r m k 0x40380128 :=
    follow at012c at012c (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at0124 : Safe r m k 0x40380124 :=
    follow finish at0128 (fun s mem => ⟨s 12 != s 28, by unfold CPU.step; dsimp only; rfl⟩)
  have at0122 : Safe r m k 0x40380122 :=
    follow at0124 at0124 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  have at011e : Safe r m k 0x4038011e :=
    follow at0122 at0122 (fun s mem => ⟨true, by unfold CPU.step; dsimp only; rfl⟩)
  exact at011e

variable (r : R) (m : Mem) (n : Nat)
local macro "decode_op" : tactic => `(tactic| (rw [CPU.run]; unfold CPU.step; dsimp only; rfl))
@[local simp] private theorem at0110 : CPU.run (n+1) ⟨0x40380110, r, m⟩ =
    CPU.run n ⟨0x40380114, upd r 12 (r 11 >>> 21), m⟩ := by decode_op
@[local simp] private theorem at0114 : CPU.run (n+1) ⟨0x40380114, r, m⟩ =
    CPU.run n ⟨if (r 12 == 0) == false then 0x403801c0 else 0x40380116, r, m⟩ := by decode_op
@[local simp] private theorem at0116 : CPU.run (n+1) ⟨0x40380116, r, m⟩ =
    CPU.run n ⟨if decide (r 29 ≤ r 11) then 0x403801c0 else 0x4038011a, r, m⟩ := by decode_op
@[local simp] private theorem at011a : CPU.run (n+1) ⟨0x4038011a,r,m⟩ =
    CPU.run n ⟨if decide (r 16 < r 11) then 0x403801d4 else 0x4038011e,r,m⟩ := by decode_op
@[local simp] private theorem at01ac : CPU.run (n+1) ⟨0x403801ac,r,m⟩ =
    CPU.run n ⟨0x403801ae, upd r 10 (r 10 + 1),m⟩ := by decode_op
@[local simp] private theorem at01ae : CPU.run (n+1) ⟨0x403801ae,r,m⟩ =
    CPU.run n ⟨0x403801b2, upd r 14 (r 14 + 0xffffffb0),m⟩ := by decode_op
@[local simp] private theorem at01b2 : CPU.run (n+1) ⟨0x403801b2,r,m⟩ =
    CPU.run n ⟨0x403801b6, upd r 12 (r 5 + r 14),m⟩ := by decode_op
@[local simp] private theorem at01b6 : CPU.run (n+1) ⟨0x403801b6,r,m⟩ =
    CPU.run n ⟨0x403801b8, upd r 11 (r 11 + 0xffffffff),m⟩ := by decode_op
@[local simp] private theorem at01b8 : CPU.run (n+1) ⟨0x403801b8,r,m⟩ =
    CPU.run n ⟨if (r 12 == 0) == false then 0x40380110 else 0x403801ba,r,m⟩ := by decode_op
@[local simp] private theorem at01ba : CPU.run (n+1) ⟨0x403801ba,r,m⟩ =
    CPU.run n ⟨0x403801bc,upd r 10 (0 + r 17),m⟩ := by decode_op
@[local simp] private theorem at01bc : CPU.run (n+1) ⟨0x403801bc,r,m⟩ =
    CPU.run n ⟨0x403801c0,r,m⟩ := by decode_op

-- The shift guard and the array bounds check both succeed on each
-- iteration. The separate comparison with ninsts can finish earlier.
private theorem checkRow (k : Nat) (small : k < 16)
    (finish : Safe r m k 0x403801c0) (ok : Safe r m k 0x4038011e) :
    Safe r m k 0x40380110 := by
  intro s h
  have last : s 16 = 15 := h.last
  have left : (s 11).toNat = k := h.left
  have shift : s 11 >>> 21 = 0#32 := by
    rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  have fits : ¬ (15#32 < s 11) := by rw [BitVec.lt_def]; change ¬ 15 < (s 11).toNat; omega
  have hs : Valid r k (live (upd s 12 0)) := h
  by_cases early : s 29 ≤ s 11
  · obtain ⟨fuel, v, out, val⟩ := finish _ hs
    refine ⟨fuel+3, v, ?_, val⟩
    simpa [upd, shift, early] using out
  · obtain ⟨fuel, v, out, val⟩ := ok _ hs
    refine ⟨fuel+4, v, ?_, val⟩
    simpa [upd, shift, early, last, fits] using out

private def advance (s : R) : R :=
  upd (upd (upd (upd s 10 (s 10 + 1)) 14 (s 14 + 0xffffffb0))
    12 (s 5 + (s 14 + 0xffffffb0))) 11 (s 11 + 0xffffffff)

private theorem offset_step (k : Nat) (s : R) (h : Valid r (k+1) (live s)) :
    s 5 + (s 14 + 0xffffffb0) = BitVec.ofNat 32 (k*80) := by
  have off : s 5 + s 14 = _ := h.distance
  rw [← BitVec.add_assoc, off, Nat.succ_mul, BitVec.ofNat_add, BitVec.add_assoc]
  change BitVec.ofNat 32 (k*80) + (0 : W) = _
  simp

private theorem reduceCount (k : Nat) (s : R) (h : Valid r (k+1) (live s)) :
    Valid r k (live (advance s)) := by
  have count : (s 10).toNat + (k+1) = (r 11).toNat := h.count
  have rem : (s 11).toNat = k+1 := h.left
  have lim := (r 11).isLt
  refine ⟨h.ra,h.sp,h.a,h.b,h.c,h.d,?_,h.row,?_,h.last,offset_step r k s h⟩
  · change (s 10 + 1).toNat + k = (r 11).toNat
    rw [BitVec.toNat_add]
    change ((s 10).toNat + 1) % 4294967296 + k = _
    omega
  · change (s 11 + 0xffffffff).toNat = k
    rw [BitVec.toNat_add]
    change ((s 11).toNat + 4294967295) % 4294967296 = k
    omega

private theorem lastStep (finish : Safe r m 0 0x403801c0) : Safe r m 0 0x403801ba := by
  intro s h
  have hr : s 17 = r 11 := h.row
  have hv : Valid r 0 (live (upd s 10 (s 17))) :=
    ⟨h.ra,h.sp,h.a,h.b,h.c,h.d,by change (s 17).toNat + 0 = _; simp [hr],h.row,h.left,h.last,h.distance⟩
  obtain ⟨fuel, v, out, val⟩ := finish _ hv
  refine ⟨fuel+2, v, ?_, val⟩
  simpa [upd] using out

private theorem countDown (finish : ∀ k, Safe r m k 0x403801c0) (k : Nat) :
    0 < k → k < 16 → Safe r m k 0x40380110 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ small
    apply checkRow r m _ small (finish _)
    apply body (finish _)
    intro s h
    have hv := reduceCount r k s h
    have off := offset_step r k s h
    by_cases zero : k = 0
    · subst k
      obtain ⟨fuel, v, out, val⟩ := lastStep r m (finish 0) _ hv
      refine ⟨fuel+5, v, ?_, val⟩
      simp at off
      simpa [advance, upd, off] using out
    · have nz : BitVec.ofNat 32 (k*80) ≠ 0#32 := by
        rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change k * 80 ≠ 0
        omega
      obtain ⟨fuel, v, out, val⟩ := ih (by omega) (by omega) _ hv
      refine ⟨fuel+5, v, ?_, val⟩
      simp at off
      simp [advance, off] at out
      simp [upd, off, nz]
      exact out

private theorem epilogue (k : Nat) : Safe r m k 0x403801c0 := by
  intro s h
  refine ⟨10, s 10, words_return r m s h.sp h.ra h.a h.b h.c h.d, ?_⟩
  have bound : (s 10).toNat + k = (r 11).toNat := h.count
  rw [BitVec.le_def]
  omega

private theorem stride (row : W) :
    (row <<< 4) + (row <<< 6) = BitVec.ofNat 32 (row.toNat * 80) := by
  rw [BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq, ← Nat.mul_add]

private theorem inBounds (nonzero : r 11 ≠ 0) (small : (r 11).toNat < 16) :
    ∃ fuel v, (CPU.run fuel ⟨0x403800c4, r, m⟩).map exitState =
      some (target (r 1) 0, v, saved r, wordsFrame r m) ∧ v ≤ r 11 := by
  have below : r 11 < 64 := by rw [BitVec.lt_def]; change _ < 64; omega
  have pos : 0 < (r 11).toNat := by
    rw [Ne, BitVec.toNat_eq] at nonzero
    change (r 11).toNat ≠ 0 at nonzero
    omega
  obtain ⟨s, reach, ra, sp, a, b, c, d, init, row, left, last, off⟩ :=
    words_loop r m nonzero below
  have valid : Valid r (r 11).toNat (live s) := by
    refine ⟨ra, sp, a, b, c, d, ?_, row, congrArg BitVec.toNat left, last, off.trans (stride _)⟩
    change (s 10).toNat + _ = _
    simp [init]
  obtain ⟨fuel, v, out, val⟩ := countDown r m (epilogue r m) _ pos small s valid
  refine ⟨fuel+28, v, ?_, val⟩
  rw [reach]
  exact out

end ShapeEdges.Count

namespace ShapeEdges
open CPU

/-- The complete words_below call returns normally under the caller's
    capacity bound and the 16-slot firmware representation invariant.
    The total reads and stack semantics are those of CPU.step. -/
theorem words_below_return (r : R) (m : Mem) (cap : r 11 < 2097152)
    (length : wordsFrame r m (r 10 + 1296) ≤ 16) :
    ∃ fuel v, (CPU.run fuel ⟨0x403800c4, r, m⟩).map exitState =
      some (target (r 1) 0, v, saved r, wordsFrame r m) ∧ v ≤ r 11 ∧ v ≤ 15 := by
  by_cases zero : r 11 = 0
  · exact ⟨25, 0, words_zero r m zero, by rw [BitVec.le_def]; exact Nat.zero_le _, by decide⟩
  by_cases miss : wordsFrame r m (r 10 + 1296) ≤ r 11
  · exact ⟨_, 0, words_outside r m zero cap miss, by rw [BitVec.le_def]; exact Nat.zero_le _, by decide⟩
  rw [BitVec.le_def] at length miss
  change _ ≤ 16 at length
  have small : (r 11).toNat < 16 := by omega
  obtain ⟨fuel, v, out, val⟩ := Count.inBounds r m zero small
  refine ⟨fuel, v, out, val, ?_⟩
  rw [BitVec.le_def] at val ⊢
  change _ ≤ 15
  omega

private theorem saved_abi (r s : R) (same : saved s = saved r) :
    abiReturn r s = s := by
  funext i
  unfold abiReturn
  split
  · have indices : i = 2 ∨ i = 8 ∨ i = 9 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨
        i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
    simp [saved] at same
    rcases indices with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;> simp_all
  · rfl

/-- Recover the unprojected machine state and the exact register
    equality used by Guard.walk. No normal-return premise remains. -/
theorem words_abi (r : R) (m : Mem) (cap : r 11 < 2097152)
    (length : wordsFrame r m (r 10 + 1296) ≤ 16) :
    ∃ n out, CPU.run n ⟨0x403800c4, r, m⟩ = some out ∧
      out.pc = target (r 1) 0 ∧ abiReturn r out.r = out.r ∧
      out.r 10 ≤ r 11 ∧ out.r 10 ≤ 15 ∧ out.m = wordsFrame r m := by
  obtain ⟨n, v, h, bound, limit⟩ := words_below_return r m cap length
  cases actual : CPU.run n ⟨0x403800c4, r, m⟩ with
  | none => simp [actual] at h
  | some out =>
    simp only [actual, Option.map_some, Option.some.injEq, exitState, Prod.mk.injEq] at h
    obtain ⟨pc, result, frame, mem⟩ := h
    subst v
    exact ⟨n, out, actual, pc, saved_abi r out.r frame, bound, limit, mem⟩

#print axioms words_below_return
#print axioms words_abi
end ShapeEdges
