import Closed

open RattleCaller
namespace ShapeEdges
open CPU
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable (r : R) (m : Mem) (n : Nat)

@[local simp] private theorem done (s : State) : CPU.run 0 s = some s := rfl

-- Specialize the same decoder used for the complete fixture runs.
-- Exposing the concrete PC first avoids reducing a large packed
-- instruction numeral in an open expression.
local macro "decode_step" : tactic => `(tactic| (rw [CPU.run]; unfold CPU.step; dsimp only; rfl))

def exitState (s : State) := (s.pc, s.r 10, saved s.r, s.m)

@[local simp] private theorem at00c4 : CPU.run (n+1) ⟨0x403800c4, r, m⟩ =
    CPU.run n ⟨0x403800c6, upd r 2 (r 2 + 0xffffffe0), m⟩ := by decode_step
@[local simp] private theorem at00c6 : CPU.run (n+1) ⟨0x403800c6, r, m⟩ =
    CPU.run n ⟨0x403800c8, r, putMem m (r 2 + 28) (r 8)⟩ := by decode_step
@[local simp] private theorem at00c8 : CPU.run (n+1) ⟨0x403800c8, r, m⟩ =
    CPU.run n ⟨0x403800ca, r, putMem m (r 2 + 24) (r 9)⟩ := by decode_step
@[local simp] private theorem at00ca : CPU.run (n+1) ⟨0x403800ca, r, m⟩ =
    CPU.run n ⟨0x403800cc, r, putMem m (r 2 + 20) (r 18)⟩ := by decode_step
@[local simp] private theorem at00cc : CPU.run (n+1) ⟨0x403800cc, r, m⟩ =
    CPU.run n ⟨0x403800ce, r, putMem m (r 2 + 16) (r 19)⟩ := by decode_step
@[local simp] private theorem at00ce : CPU.run (n+1) ⟨0x403800ce, r, m⟩ =
    CPU.run n ⟨0x403800d0, r, putMem m (r 2 + 12) (r 20)⟩ := by decode_step
@[local simp] private theorem at00d0 : CPU.run (n+1) ⟨0x403800d0, r, m⟩ =
    CPU.run n ⟨0x403800d2, r, putMem m (r 2 + 8) (r 21)⟩ := by decode_step
@[local simp] private theorem at00d2 : CPU.run (n+1) ⟨0x403800d2, r, m⟩ =
    CPU.run n ⟨0x403800d4, r, putMem m (r 2 + 4) (r 22)⟩ := by decode_step
@[local simp] private theorem at00d4 : CPU.run (n+1) ⟨0x403800d4, r, m⟩ =
    CPU.run n ⟨0x403800d6, r, putMem m (r 2 + 0) (r 23)⟩ := by decode_step
@[local simp] private theorem at00d6 : CPU.run (n+1) ⟨0x403800d6, r, m⟩ =
    CPU.run n ⟨0x403800d8, upd r 12 (0 + r 10), m⟩ := by decode_step
@[local simp] private theorem at00d8 : CPU.run (n+1) ⟨0x403800d8, r, m⟩ =
    CPU.run n ⟨0x403800dc, upd r 10 (0 + 64), m⟩ := by decode_step
@[local simp] private theorem at00dc : CPU.run (n+1) ⟨0x403800dc, r, m⟩ =
    CPU.run n ⟨0x403800de, upd r 17 (0 + r 11), m⟩ := by decode_step
@[local simp] private theorem at00de : CPU.run (n+1) ⟨0x403800de, r, m⟩ =
    CPU.run n ⟨if decide (r 11 < r 10) then 0x403800e6 else 0x403800e2, r, m⟩ := by decode_step
@[local simp] private theorem at00e6 : CPU.run (n+1) ⟨0x403800e6, r, m⟩ =
    CPU.run n ⟨if (r 11 == 0) == true then 0x403801be else 0x403800e8, r, m⟩ := by decode_step
@[local simp] private theorem at01be : CPU.run (n+1) ⟨0x403801be, r, m⟩ =
    CPU.run n ⟨0x403801c0, upd r 10 (0), m⟩ := by decode_step
@[local simp] private theorem at01c0 : CPU.run (n+1) ⟨0x403801c0, r, m⟩ =
    CPU.run n ⟨0x403801c2, upd r 8 (m (r 2 + 28)), m⟩ := by decode_step
@[local simp] private theorem at01c2 : CPU.run (n+1) ⟨0x403801c2, r, m⟩ =
    CPU.run n ⟨0x403801c4, upd r 9 (m (r 2 + 24)), m⟩ := by decode_step
@[local simp] private theorem at01c4 : CPU.run (n+1) ⟨0x403801c4, r, m⟩ =
    CPU.run n ⟨0x403801c6, upd r 18 (m (r 2 + 20)), m⟩ := by decode_step
@[local simp] private theorem at01c6 : CPU.run (n+1) ⟨0x403801c6, r, m⟩ =
    CPU.run n ⟨0x403801c8, upd r 19 (m (r 2 + 16)), m⟩ := by decode_step
@[local simp] private theorem at01c8 : CPU.run (n+1) ⟨0x403801c8, r, m⟩ =
    CPU.run n ⟨0x403801ca, upd r 20 (m (r 2 + 12)), m⟩ := by decode_step
@[local simp] private theorem at01ca : CPU.run (n+1) ⟨0x403801ca, r, m⟩ =
    CPU.run n ⟨0x403801cc, upd r 21 (m (r 2 + 8)), m⟩ := by decode_step
@[local simp] private theorem at01cc : CPU.run (n+1) ⟨0x403801cc, r, m⟩ =
    CPU.run n ⟨0x403801ce, upd r 22 (m (r 2 + 4)), m⟩ := by decode_step
@[local simp] private theorem at01ce : CPU.run (n+1) ⟨0x403801ce, r, m⟩ =
    CPU.run n ⟨0x403801d0, upd r 23 (m (r 2 + 0)), m⟩ := by decode_step
@[local simp] private theorem at01d0 : CPU.run (n+1) ⟨0x403801d0, r, m⟩ =
    CPU.run n ⟨0x403801d2, upd r 2 (r 2 + 32), m⟩ := by decode_step
@[local simp] private theorem at01d2 : CPU.run (n+1) ⟨0x403801d2, r, m⟩ =
    CPU.run n ⟨target (r 1) 0, r, m⟩ := by decode_step

private theorem restore (x : W) : x + 0xffffffe0 + 32 = x := by
  rw [BitVec.add_assoc]
  change x + (0 : W) = x
  simp

def wordsFrame : Mem :=
  let sp := r 2 + 0xffffffe0
  let m := putMem m (sp + 28) (r 8)
  let m := putMem m (sp + 24) (r 9)
  let m := putMem m (sp + 20) (r 18)
  let m := putMem m (sp + 16) (r 19)
  let m := putMem m (sp + 12) (r 20)
  let m := putMem m (sp + 8) (r 21)
  let m := putMem m (sp + 4) (r 22)
  let m := putMem m (sp + 0) (r 23)
  m

theorem words_zero (row : r 11 = 0) :
    (CPU.run 25 ⟨0x403800c4, r, m⟩).map exitState =
      some (target (r 1) 0, 0, saved r, wordsFrame r m) := by
  simp [upd, row, exitState, saved, wordsFrame, putMem]
  exact restore (r 2)

@[local simp] private theorem at00e2 : CPU.run (n+1) ⟨0x403800e2, r, m⟩ =
    CPU.run n ⟨0x403800e6, upd r 17 (0 + 64), m⟩ := by decode_step
@[local simp] private theorem at00e8 : CPU.run (n+1) ⟨0x403800e8, r, m⟩ =
    CPU.run n ⟨0x403800ea, upd r 14 (0), m⟩ := by decode_step
@[local simp] private theorem at00ea : CPU.run (n+1) ⟨0x403800ea, r, m⟩ =
    CPU.run n ⟨0x403800ec, upd r 10 (0), m⟩ := by decode_step
@[local simp] private theorem at00ec : CPU.run (n+1) ⟨0x403800ec, r, m⟩ =
    CPU.run n ⟨0x403800f0, upd r 29 (m (r 12 + 1296)), m⟩ := by decode_step
@[local simp] private theorem at00f0 : CPU.run (n+1) ⟨0x403800f0, r, m⟩ =
    CPU.run n ⟨0x403800f4, upd r 5 (r 17 <<< 4), m⟩ := by decode_step
@[local simp] private theorem at00f4 : CPU.run (n+1) ⟨0x403800f4, r, m⟩ =
    CPU.run n ⟨0x403800f8, upd r 13 (r 17 <<< 6), m⟩ := by decode_step
@[local simp] private theorem at00f8 : CPU.run (n+1) ⟨0x403800f8, r, m⟩ =
    CPU.run n ⟨0x403800fc, upd r 15 (r 11 <<< 4), m⟩ := by decode_step
@[local simp] private theorem at00fc : CPU.run (n+1) ⟨0x403800fc, r, m⟩ =
    CPU.run n ⟨0x40380100, upd r 9 (r 11 <<< 6), m⟩ := by decode_step
@[local simp] private theorem at0100 : CPU.run (n+1) ⟨0x40380100, r, m⟩ =
    CPU.run n ⟨0x40380102, upd r 16 (15), m⟩ := by decode_step
@[local simp] private theorem at0102 : CPU.run (n+1) ⟨0x40380102, r, m⟩ =
    CPU.run n ⟨0x40380104, upd r 5 (r 5 + r 13), m⟩ := by decode_step
@[local simp] private theorem at0104 : CPU.run (n+1) ⟨0x40380104, r, m⟩ =
    CPU.run n ⟨0x40380106, upd r 28 (13), m⟩ := by decode_step
@[local simp] private theorem at0106 : CPU.run (n+1) ⟨0x40380106, r, m⟩ =
    CPU.run n ⟨0x40380108, upd r 15 (r 15 + r 9), m⟩ := by decode_step
@[local simp] private theorem at0108 : CPU.run (n+1) ⟨0x40380108, r, m⟩ =
    CPU.run n ⟨0x4038010c, upd r 30 (r 12 + r 15), m⟩ := by decode_step
@[local simp] private theorem at010c : CPU.run (n+1) ⟨0x4038010c, r, m⟩ =
    CPU.run n ⟨0x4038010e, upd r 6 (3), m⟩ := by decode_step
@[local simp] private theorem at010e : CPU.run (n+1) ⟨0x4038010e, r, m⟩ =
    CPU.run n ⟨0x40380110, upd r 7 (1), m⟩ := by decode_step
@[local simp] private theorem at0110 : CPU.run (n+1) ⟨0x40380110, r, m⟩ =
    CPU.run n ⟨0x40380114, upd r 12 (r 11 >>> 21), m⟩ := by decode_step
@[local simp] private theorem at0114 : CPU.run (n+1) ⟨0x40380114, r, m⟩ =
    CPU.run n ⟨if (r 12 == 0) == false then 0x403801c0 else 0x40380116, r, m⟩ := by decode_step
@[local simp] private theorem at0116 : CPU.run (n+1) ⟨0x40380116, r, m⟩ =
    CPU.run n ⟨if decide (r 29 ≤ r 11) then 0x403801c0 else 0x4038011a, r, m⟩ := by decode_step

private theorem words_enter :
    CPU.run (n+9) ⟨0x403800c4, r, m⟩ =
    CPU.run n ⟨0x403800d6, upd r 2 (r 2 + 0xffffffe0), wordsFrame r m⟩ := by
  simp [upd, wordsFrame]

private theorem words_miss (nonzero : r 11 ≠ 0) (cap : r 11 < 2097152)
    (outside : m (r 10 + 1296) ≤ r 11) :
    ∃ s, CPU.run (n + if r 11 < 64 then 22 else 23) ⟨0x403800d6, r, m⟩ =
      CPU.run n ⟨0x403801c0, s, m⟩ ∧ s 2 = r 2 ∧ s 10 = 0 ∧ s 1 = r 1 ∧
      s 24 = r 24 ∧ s 25 = r 25 ∧ s 26 = r 26 ∧ s 27 = r 27 := by
  have shift : r 11 >>> 21 = 0#32 := by
    rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [BitVec.lt_def] at cap
    exact Nat.div_eq_of_lt cap
  simp at outside nonzero
  by_cases small : r 11 < 64#32 <;>
    simp [upd, small, nonzero, shift, outside] <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem words_return (s : R) (sp : s 2 = r 2 + 0xffffffe0)
    (ra : s 1 = r 1) (a : s 24 = r 24) (b : s 25 = r 25)
    (c : s 26 = r 26) (d : s 27 = r 27) :
    (CPU.run 10 ⟨0x403801c0, s, wordsFrame r m⟩).map exitState =
      some (target (r 1) 0, s 10, saved r, wordsFrame r m) := by
  simp [upd, sp, ra, a, b, c, d, exitState, saved, wordsFrame, putMem]
  exact restore (r 2)

/-- The low row guard alone only enforces a 21-bit upper bound.
    Any nonzero admitted row outside the function's own length returns
    immediately, including rows beyond the fixture's array capacity. -/
theorem words_outside (nonzero : r 11 ≠ 0) (cap : r 11 < 2097152)
    (outside : wordsFrame r m (r 10 + 1296) ≤ r 11) :
    (CPU.run (if r 11 < 64 then 41 else 42) ⟨0x403800c4, r, m⟩).map exitState =
      some (target (r 1) 0, 0, saved r, wordsFrame r m) := by
  obtain ⟨s, h, sp, zero, ra, a, b, c, d⟩ := words_miss (upd r 2 (r 2 + 0xffffffe0))
    (wordsFrame r m) 10 nonzero cap outside
  have fuel : (if r 11 < 64 then 41 else 42) =
      (10 + if r 11 < 64 then 22 else 23) + 9 := by split <;> rfl
  rw [fuel, words_enter]
  have out := words_return r m s sp ra a b c d
  rw [zero] at out
  exact (congrArg (Option.map exitState) h).trans out

#print axioms words_outside

-- In-range setup computes the byte distance to the end of the scan.
theorem words_loop (nonzero : r 11 ≠ 0) (small : r 11 < 64) :
    ∃ s, (∀ fuel, CPU.run (fuel+28) ⟨0x403800c4, r, m⟩ =
      CPU.run fuel ⟨0x40380110, s, wordsFrame r m⟩) ∧
      s 1 = r 1 ∧ s 2 = r 2 + 0xffffffe0 ∧ s 24 = r 24 ∧ s 25 = r 25 ∧
      s 26 = r 26 ∧ s 27 = r 27 ∧ s 10 = 0 ∧ s 17 = r 11 ∧ s 11 = r 11 ∧ s 16 = 15 ∧
      s 5 + s 14 = ((r 11 <<< 4) + (r 11 <<< 6)) := by
  simp at nonzero small
  simp [upd, small, nonzero, wordsFrame]
  refine ⟨_, fun _ => rfl, ?_⟩
  simp [upd]

-- Stale version path through the table lookup.
@[local simp] private theorem at1494 : CPU.run (n+1) ⟨0x40381494, r, m⟩ =
    CPU.run n ⟨0x40381496, upd r 2 (r 2 + 0xffffffb0), m⟩ := by decode_step
@[local simp] private theorem at1496 : CPU.run (n+1) ⟨0x40381496, r, m⟩ =
    CPU.run n ⟨0x40381498, r, putMem m (r 2 + 76) (r 1)⟩ := by decode_step
@[local simp] private theorem at1498 : CPU.run (n+1) ⟨0x40381498, r, m⟩ =
    CPU.run n ⟨0x4038149a, r, putMem m (r 2 + 72) (r 8)⟩ := by decode_step
@[local simp] private theorem at149a : CPU.run (n+1) ⟨0x4038149a, r, m⟩ =
    CPU.run n ⟨0x4038149c, r, putMem m (r 2 + 68) (r 9)⟩ := by decode_step
@[local simp] private theorem at149c : CPU.run (n+1) ⟨0x4038149c, r, m⟩ =
    CPU.run n ⟨0x4038149e, r, putMem m (r 2 + 64) (r 18)⟩ := by decode_step
@[local simp] private theorem at149e : CPU.run (n+1) ⟨0x4038149e, r, m⟩ =
    CPU.run n ⟨0x403814a0, r, putMem m (r 2 + 60) (r 19)⟩ := by decode_step
@[local simp] private theorem at14a0 : CPU.run (n+1) ⟨0x403814a0, r, m⟩ =
    CPU.run n ⟨0x403814a2, r, putMem m (r 2 + 56) (r 20)⟩ := by decode_step
@[local simp] private theorem at14a2 : CPU.run (n+1) ⟨0x403814a2, r, m⟩ =
    CPU.run n ⟨0x403814a4, r, putMem m (r 2 + 52) (r 21)⟩ := by decode_step
@[local simp] private theorem at14a4 : CPU.run (n+1) ⟨0x403814a4, r, m⟩ =
    CPU.run n ⟨0x403814a6, r, putMem m (r 2 + 48) (r 22)⟩ := by decode_step
@[local simp] private theorem at14a6 : CPU.run (n+1) ⟨0x403814a6, r, m⟩ =
    CPU.run n ⟨0x403814a8, r, putMem m (r 2 + 44) (r 23)⟩ := by decode_step
@[local simp] private theorem at14a8 : CPU.run (n+1) ⟨0x403814a8, r, m⟩ =
    CPU.run n ⟨0x403814aa, r, putMem m (r 2 + 40) (r 24)⟩ := by decode_step
@[local simp] private theorem at14aa : CPU.run (n+1) ⟨0x403814aa, r, m⟩ =
    CPU.run n ⟨0x403814ac, r, putMem m (r 2 + 36) (r 25)⟩ := by decode_step
@[local simp] private theorem at14ac : CPU.run (n+1) ⟨0x403814ac, r, m⟩ =
    CPU.run n ⟨0x403814ae, r, putMem m (r 2 + 32) (r 26)⟩ := by decode_step
@[local simp] private theorem at14ae : CPU.run (n+1) ⟨0x403814ae, r, m⟩ =
    CPU.run n ⟨0x403814b0, r, putMem m (r 2 + 28) (r 27)⟩ := by decode_step
@[local simp] private theorem at14b0 : CPU.run (n+1) ⟨0x403814b0, r, m⟩ =
    CPU.run n ⟨0x403814b2, upd r 22 (0 + r 12), m⟩ := by decode_step
@[local simp] private theorem at14b2 : CPU.run (n+1) ⟨0x403814b2, r, m⟩ =
    CPU.run n ⟨0x403814b4, upd r 13 (m (r 11 + 0)), m⟩ := by decode_step
@[local simp] private theorem at14b4 : CPU.run (n+1) ⟨0x403814b4, r, m⟩ =
    CPU.run n ⟨0x403814b6, upd r 12 (0xffffffff), m⟩ := by decode_step
@[local simp] private theorem at14b6 : CPU.run (n+1) ⟨0x403814b6, r, m⟩ =
    CPU.run n ⟨if r 13 == r 12 then 0x403817a0 else 0x403814ba, r, m⟩ := by decode_step
@[local simp] private theorem at14ba : CPU.run (n+1) ⟨0x403814ba, r, m⟩ =
    CPU.run n ⟨0x403814be, upd r 25 (m (r 10 + 20)), m⟩ := by decode_step
@[local simp] private theorem at14be : CPU.run (n+1) ⟨0x403814be, r, m⟩ =
    CPU.run n ⟨0x403814c2, upd r 31 (m (r 10 + 4)), m⟩ := by decode_step
@[local simp] private theorem at14c2 : CPU.run (n+1) ⟨0x403814c2, r, m⟩ =
    CPU.run n ⟨0x403814c6, upd r 28 (m (r 10 + 0)), m⟩ := by decode_step
@[local simp] private theorem at14c6 : CPU.run (n+1) ⟨0x403814c6, r, m⟩ =
    CPU.run n ⟨0x403814ca, upd r 18 (m (r 25 + 1412)), m⟩ := by decode_step
@[local simp] private theorem at14ca : CPU.run (n+1) ⟨0x403814ca, r, m⟩ =
    CPU.run n ⟨0x403814ce, upd r 29 (m (r 25 + 1408)), m⟩ := by decode_step
@[local simp] private theorem at14ce : CPU.run (n+1) ⟨0x403814ce, r, m⟩ =
    CPU.run n ⟨if r 31 == r 18 then 0x403814dc else 0x403814d2, r, m⟩ := by decode_step
@[local simp] private theorem at14d2 : CPU.run (n+1) ⟨0x403814d2, r, m⟩ =
    CPU.run n ⟨0x403814d6, upd r 12 (if r 18 < r 31 then 1 else 0), m⟩ := by decode_step
@[local simp] private theorem at14d6 : CPU.run (n+1) ⟨0x403814d6, r, m⟩ =
    CPU.run n ⟨if r 12 != 0 then 0x40381714 else 0x403814da, r, m⟩ := by decode_step
@[local simp] private theorem at14dc : CPU.run (n+1) ⟨0x403814dc, r, m⟩ =
    CPU.run n ⟨0x403814e0, upd r 12 (if r 29 < r 28 then 1 else 0), m⟩ := by decode_step
@[local simp] private theorem at14e0 : CPU.run (n+1) ⟨0x403814e0, r, m⟩ =
    CPU.run n ⟨if r 12 != 0 then 0x40381714 else 0x403814e4, r, m⟩ := by decode_step
@[local simp] private theorem at1714 : CPU.run (n+1) ⟨0x40381714, r, m⟩ =
    CPU.run n ⟨0x40381716, upd r 11 (0), m⟩ := by decode_step
@[local simp] private theorem at1716 : CPU.run (n+1) ⟨0x40381716, r, m⟩ =
    CPU.run n ⟨0x40381718, upd r 10 (0 + r 11), m⟩ := by decode_step
@[local simp] private theorem at1718 : CPU.run (n+1) ⟨0x40381718, r, m⟩ =
    CPU.run n ⟨0x4038171a, upd r 1 (m (r 2 + 76)), m⟩ := by decode_step
@[local simp] private theorem at171a : CPU.run (n+1) ⟨0x4038171a, r, m⟩ =
    CPU.run n ⟨0x4038171c, upd r 8 (m (r 2 + 72)), m⟩ := by decode_step
@[local simp] private theorem at171c : CPU.run (n+1) ⟨0x4038171c, r, m⟩ =
    CPU.run n ⟨0x4038171e, upd r 9 (m (r 2 + 68)), m⟩ := by decode_step
@[local simp] private theorem at171e : CPU.run (n+1) ⟨0x4038171e, r, m⟩ =
    CPU.run n ⟨0x40381720, upd r 18 (m (r 2 + 64)), m⟩ := by decode_step
@[local simp] private theorem at1720 : CPU.run (n+1) ⟨0x40381720, r, m⟩ =
    CPU.run n ⟨0x40381722, upd r 19 (m (r 2 + 60)), m⟩ := by decode_step
@[local simp] private theorem at1722 : CPU.run (n+1) ⟨0x40381722, r, m⟩ =
    CPU.run n ⟨0x40381724, upd r 20 (m (r 2 + 56)), m⟩ := by decode_step
@[local simp] private theorem at1724 : CPU.run (n+1) ⟨0x40381724, r, m⟩ =
    CPU.run n ⟨0x40381726, upd r 21 (m (r 2 + 52)), m⟩ := by decode_step
@[local simp] private theorem at1726 : CPU.run (n+1) ⟨0x40381726, r, m⟩ =
    CPU.run n ⟨0x40381728, upd r 22 (m (r 2 + 48)), m⟩ := by decode_step
@[local simp] private theorem at1728 : CPU.run (n+1) ⟨0x40381728, r, m⟩ =
    CPU.run n ⟨0x4038172a, upd r 23 (m (r 2 + 44)), m⟩ := by decode_step
@[local simp] private theorem at172a : CPU.run (n+1) ⟨0x4038172a, r, m⟩ =
    CPU.run n ⟨0x4038172c, upd r 24 (m (r 2 + 40)), m⟩ := by decode_step
@[local simp] private theorem at172c : CPU.run (n+1) ⟨0x4038172c, r, m⟩ =
    CPU.run n ⟨0x4038172e, upd r 25 (m (r 2 + 36)), m⟩ := by decode_step
@[local simp] private theorem at172e : CPU.run (n+1) ⟨0x4038172e, r, m⟩ =
    CPU.run n ⟨0x40381730, upd r 26 (m (r 2 + 32)), m⟩ := by decode_step
@[local simp] private theorem at1730 : CPU.run (n+1) ⟨0x40381730, r, m⟩ =
    CPU.run n ⟨0x40381732, upd r 27 (m (r 2 + 28)), m⟩ := by decode_step
@[local simp] private theorem at1732 : CPU.run (n+1) ⟨0x40381732, r, m⟩ =
    CPU.run n ⟨0x40381734, upd r 2 (r 2 + 80), m⟩ := by decode_step
@[local simp] private theorem at1734 : CPU.run (n+1) ⟨0x40381734, r, m⟩ =
    CPU.run n ⟨target (r 1) 0, r, m⟩ := by decode_step

-- Use the contents visible after the prologue. The address and table
-- can even alias frame slots. No separation axiom is required here.
def tableFrame : Mem :=
  let sp := r 2 + 0xffffffb0
  let m := putMem m (sp + 76) (r 1)
  let m := putMem m (sp + 72) (r 8)
  let m := putMem m (sp + 68) (r 9)
  let m := putMem m (sp + 64) (r 18)
  let m := putMem m (sp + 60) (r 19)
  let m := putMem m (sp + 56) (r 20)
  let m := putMem m (sp + 52) (r 21)
  let m := putMem m (sp + 48) (r 22)
  let m := putMem m (sp + 44) (r 23)
  let m := putMem m (sp + 40) (r 24)
  let m := putMem m (sp + 36) (r 25)
  let m := putMem m (sp + 32) (r 26)
  let m := putMem m (sp + 28) (r 27)
  m

private theorem frame :
    CPU.run (n+14) ⟨0x40381494, r, m⟩ =
    CPU.run n ⟨0x403814b0, upd r 2 (r 2 + 0xffffffb0), tableFrame r m⟩ := by
  simp [upd, tableFrame]

/-- The table's newest load version and the requested version are
    unsigned 64-bit quantities represented as little-endian word pairs. -/
def version (p : W) : Nat :=
  (m (p + 4)).toNat * 4294967296 + (m p).toNat

private theorem older (a b x y : W)
    (h : a.toNat * 4294967296 + b.toNat < x.toNat * 4294967296 + y.toNat) :
    a < x ∨ x = a ∧ b < y := by
  have hb := b.isLt
  have hy := y.isLt
  simp only [BitVec.lt_def, BitVec.toNat_eq] at *
  omega

private theorem stale (valid : m (r 11) ≠ 0xffffffff)
    (old : version m (m (r 10 + 20) + 1408) < version m (r 10)) :
    ∃ s, CPU.run (n+12) ⟨0x403814b0, r, m⟩ =
      CPU.run n ⟨0x40381714, s, m⟩ ∧ s 2 = r 2 := by
  unfold version at old
  rw [BitVec.add_assoc] at old
  rcases older (m (m (r 10 + 20) + 1412)) (m (m (r 10 + 20) + 1408))
      (m (r 10 + 4)) (m (r 10)) old with high | ⟨same, low⟩
  · have different : m (r 10 + 4) ≠ m (m (r 10 + 20) + 1412) := by
      intro eq
      rw [eq, BitVec.lt_def] at high
      exact Nat.lt_irrefl _ high
    simp at valid high different
    simp [upd, valid, different, high]
    exact ⟨_, rfl, rfl⟩
  · simp at valid same low
    simp [upd, valid, same, low]
    exact ⟨_, rfl, rfl⟩

theorem table_return (s : R) (sp : s 2 = r 2 + 0xffffffb0) :
    (CPU.run 17 ⟨0x40381714, s, tableFrame r m⟩).map exitState =
      some (target (r 1) 0, 0, saved r, tableFrame r m) := by
  simp [upd, sp, exitState, saved, tableFrame, putMem]
  rw [BitVec.add_assoc]
  change r 2 + (0 : W) = r 2
  simp

theorem alone_stale (valid : tableFrame r m (r 11) ≠ 0xffffffff)
    (old : version (tableFrame r m) (tableFrame r m (r 10 + 20) + 1408) <
      version (tableFrame r m) (r 10)) :
    (CPU.run 43 ⟨0x40381494, r, m⟩).map exitState =
      some (target (r 1) 0, 0, saved r, tableFrame r m) := by
  obtain ⟨s, h, sp⟩ := stale (upd r 2 (r 2 + 0xffffffb0)) (tableFrame r m) 17 valid old
  rw [frame r m 29, h]
  exact table_return r m s sp

#print axioms words_zero
#print axioms alone_stale

@[local simp] private theorem at14da : CPU.run (n+1) ⟨0x403814da, r, m⟩ =
    CPU.run n ⟨0x403814e4, r, m⟩ := by decode_step

/-- Low and high halves of the requested version and newest table version. -/
def versionRegs := (r 28, r 29, r 31, r 18)
def versionWords (p : W) :=
  (m p, m (m (p + 20) + 1408), m (p + 4), m (m (p + 20) + 1412))

private theorem fresh (valid : m (r 11) ≠ 0xffffffff)
    (newer : version m (r 10) ≤ version m (m (r 10 + 20) + 1408)) :
    ∃ fuel s, (∀ k, CPU.run (k+fuel) ⟨0x403814b0, r, m⟩ =
      CPU.run k ⟨0x403814e4, s, m⟩) ∧ s 2 = r 2 ∧ s 25 = m (r 10 + 20) ∧
      versionRegs s = versionWords m (r 10) ∧ (fuel = 12 ∨ fuel = 13) := by
  unfold version at newer
  rw [BitVec.add_assoc] at newer
  change _ ≤ (m (m (r 10 + 20) + 1412)).toNat * 4294967296 + _ at newer
  simp at valid newer
  by_cases same : m (r 10 + 4#32) = m (m (r 10 + 20#32) + 1412#32)
  · have low : ¬m (m (r 10 + 20#32) + 1408#32) < m (r 10) := by
      rw [same] at newer
      rw [BitVec.lt_def]
      omega
    refine ⟨12, ?_⟩
    simp [upd, valid, same, low, versionWords]
    exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩
  · have high : ¬m (m (r 10 + 20#32) + 1412#32) < m (r 10 + 4#32) := by
      have lim := (m (m (r 10 + 20#32) + 1408#32)).isLt
      rw [BitVec.lt_def]
      omega
    refine ⟨13, ?_⟩
    simp [upd, valid, same, high]
    exact ⟨_, fun _ => rfl, rfl, rfl, rfl⟩

theorem table_lookup (valid : tableFrame r m (r 11) ≠ 0xffffffff)
    (newer : version (tableFrame r m) (r 10) ≤
      version (tableFrame r m) (tableFrame r m (r 10 + 20) + 1408)) :
    ∃ fuel s, (∀ k, CPU.run (k+fuel) ⟨0x40381494, r, m⟩ =
      CPU.run k ⟨0x403814e4, s, tableFrame r m⟩) ∧
      s 2 = r 2 + 0xffffffb0 ∧ s 25 = tableFrame r m (r 10 + 20) ∧
      versionRegs s = versionWords (tableFrame r m) (r 10) ∧ (fuel = 26 ∨ fuel = 27) := by
  obtain ⟨fuel, s, ran, sp, base, versions, steps⟩ :=
    fresh (upd r 2 (r 2 + 0xffffffb0)) (tableFrame r m) valid newer
  refine ⟨fuel+14, s, fun k => ?_, sp, base, versions, by omega⟩
  rw [← Nat.add_assoc, frame, ran]

end ShapeEdges
