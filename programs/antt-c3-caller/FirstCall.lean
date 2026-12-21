import Words
import Lookup

open RattleCaller
namespace ShapeEdges
open CPU
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable (r : R) (m : Mem) (n : Nat)

local macro "decode_step" : tactic => `(tactic| (rw [CPU.run]; unfold CPU.step; dsimp only; rfl))
@[local simp] private theorem at1282 : CPU.run (n+1) ⟨0x40381282, r, m⟩ =
    CPU.run n ⟨0x40381286, (upd r 8 (m (r 12 + 132))), m⟩ := by decode_step
@[local simp] private theorem at1286 : CPU.run (n+1) ⟨0x40381286, r, m⟩ =
    CPU.run n ⟨0x4038128a, (upd r 11 (r 8 >>> 21)), m⟩ := by decode_step
@[local simp] private theorem at128a : CPU.run (n+1) ⟨0x4038128a, r, m⟩ =
    CPU.run n ⟨(if (r 11 == 0) == false then 0x403812e0 else 0x4038128c), r, m⟩ := by decode_step
@[local simp] private theorem at128c : CPU.run (n+1) ⟨0x4038128c, r, m⟩ =
    CPU.run n ⟨0x40381290, (upd r 18 (m (r 10 + 12))), m⟩ := by decode_step
@[local simp] private theorem at1290 : CPU.run (n+1) ⟨0x40381290, r, m⟩ =
    CPU.run n ⟨0x40381292, (upd r 19 (0 + r 10)), m⟩ := by decode_step
@[local simp] private theorem at1292 : CPU.run (n+1) ⟨0x40381292, r, m⟩ =
    CPU.run n ⟨0x40381294, (upd r 10 (0 + r 18)), m⟩ := by decode_step
@[local simp] private theorem at1294 : CPU.run (n+1) ⟨0x40381294, r, m⟩ =
    CPU.run n ⟨0x40381296, (upd r 11 (0 + r 8)), m⟩ := by decode_step
@[local simp] private theorem at1296 : CPU.run (n+1) ⟨0x40381296, r, m⟩ =
    CPU.run n ⟨0x40381298, (upd r 20 (0 + r 13)), m⟩ := by decode_step
@[local simp] private theorem at1298 : CPU.run (n+1) ⟨0x40381298, r, m⟩ =
    CPU.run n ⟨0x4038129c, (upd r 1 0x40380298), m⟩ := by decode_step
@[local simp] private theorem at129c : CPU.run (n+1) ⟨0x4038129c, r, m⟩ =
    CPU.run n ⟨(target (r 1) (-468)), (upd r 1 0x403812a0), m⟩ := by decode_step
@[local simp] private theorem at12a0 : CPU.run (n+1) ⟨0x403812a0, r, m⟩ =
    CPU.run n ⟨0x403812a4, (upd r 9 (r 10 &&& 1)), m⟩ := by decode_step
@[local simp] private theorem at12a4 : CPU.run (n+1) ⟨0x403812a4, r, m⟩ =
    CPU.run n ⟨0x403812a6, (upd r 10 (0 + r 19)), m⟩ := by decode_step
@[local simp] private theorem at12a6 : CPU.run (n+1) ⟨0x403812a6, r, m⟩ =
    CPU.run n ⟨0x403812a8, (upd r 11 (0 + r 20)), m⟩ := by decode_step
@[local simp] private theorem at12a8 : CPU.run (n+1) ⟨0x403812a8, r, m⟩ =
    CPU.run n ⟨0x403812aa, (upd r 12 (0 + r 9)), m⟩ := by decode_step
@[local simp] private theorem at12aa : CPU.run (n+1) ⟨0x403812aa, r, m⟩ =
    CPU.run n ⟨0x403812ae, (upd r 1 0x403812aa), m⟩ := by decode_step
@[local simp] private theorem at12ae : CPU.run (n+1) ⟨0x403812ae, r, m⟩ =
    CPU.run n ⟨(target (r 1) 490), (upd r 1 0x403812b2), m⟩ := by decode_step

@[local simp] private theorem toWords : target 0x40380298#32 (-468) = 0x403800c4 := by decide
@[local simp] private theorem toAlone : target 0x403812aa#32 490 = 0x40381494 := by decide
@[local simp] private theorem done (s : State) : CPU.run 0 s = some s := rfl
@[local simp] private theorem capacity (row : W) : (row >>> 21) = 0#32 ↔ row < 2097152#32 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.lt_def]
  change row.toNat / 2097152 = 0 ↔ row.toNat < 2097152
  omega

/-- Registers just after the first JALR of the capacity-checked path. -/
def wordsArgs : R :=
  let row := m (r 12 + 132)
  let func := m (r 10 + 12)
  let a := upd (upd r 8 row) 11 (row >>> 21)
  let b := upd (upd a 18 func) 19 (r 10)
  let c := upd (upd b 10 func) 11 row
  let d := upd (upd c 20 (r 13)) 1 0x40380298
  upd d 1 0x403812a0

private theorem enter (cap : m (r 12 + 132) < 2097152) :
    CPU.run (n+10) ⟨0x40381282, r, m⟩ =
      CPU.run n ⟨0x403800c4, wordsArgs r m, m⟩ := by
  simp at cap
  simp [upd, wordsArgs, cap]

theorem capacity_reject (large : ¬m (r 12 + 132) < 2097152) :
    (CPU.run 3 ⟨0x40381282, r, m⟩).map (fun s => (s.pc, s.r 10, s.m)) =
      some (0x403812e0, r 10, m) := by
  simp at large
  simp [upd, large]

private theorem proceed :
    ∃ t, CPU.run 6 ⟨0x403812a0, r, m⟩ = some (⟨0x40381494, t, m⟩ : State) ∧
      t 1 = 0x403812b2 ∧ t 10 = r 19 ∧ t 11 = r 20 ∧ t 12 = r 10 &&& 1 ∧
      t 2 = r 2 ∧ t 8 = r 8 ∧ t 9 = r 10 &&& 1 ∧ t 18 = r 18 := by
  simp [upd]

theorem run_join {p q : State} (a b : Nat) (h : CPU.run a p = some q) :
    CPU.run (b+a) p = CPU.run b q := by
  induction a generalizing p with
  | zero => simp [CPU.run] at h; subst q; rfl
  | succ a ih =>
    rw [Nat.add_succ]
    rw [CPU.run] at h ⊢
    cases hs : CPU.step p with
    | none => simp [hs] at h
    | some z =>
      rw [hs] at h
      exact ih h

/-- Execute the linked capacity test, first call (including all scan
    iterations) and second JALR. The observed words count is taken from
    the intermediate state at the first return, never supplied as input. -/
theorem first_call (cap : m (r 12 + 132) < 2097152)
    (length : wordsFrame (wordsArgs r m) m (m (r 10 + 12) + 1296) ≤ 16) :
    ∃ fuel out t,
      CPU.run (fuel+10) ⟨0x40381282, r, m⟩ = some out ∧
      out.pc = 0x403812a0 ∧ out.r 10 ≤ m (r 12 + 132) ∧ out.r 10 ≤ 15 ∧
      CPU.run (6+fuel+10) ⟨0x40381282, r, m⟩ = some (⟨0x40381494, t, out.m⟩ : State) ∧
      t 1 = 0x403812b2 ∧ t 10 = r 10 ∧ t 11 = r 13 ∧ t 12 = out.r 10 &&& 1 ∧
      t 2 = r 2 ∧ t 8 = m (r 12 + 132) ∧ t 9 = out.r 10 &&& 1 ∧ t 18 = m (r 10 + 12) ∧
      out.m = wordsFrame (wordsArgs r m) m := by
  obtain ⟨k, ⟨pc, s, mem⟩, ran, ret, abi, bound, limit, memory⟩ :=
    words_abi (wordsArgs r m) m cap length
  have retWords : target 0x403812a0#32 0 = 0x403812a0 := by decide
  simp [wordsArgs, upd, retWords] at ret
  subst pc
  obtain ⟨t, next, ra, a, b, c, sp, row, bit, func⟩ := proceed s mem
  refine ⟨k, ⟨0x403812a0, s, mem⟩, t, ?_, rfl, bound, limit, ?_, ra, ?_, ?_, c, ?_, ?_, bit, ?_, memory⟩
  · rw [enter r m _ cap]; exact ran
  · rw [enter r m _ cap, run_join _ _ ran]; exact next
  · exact a.trans (congrFun abi 19).symm
  · exact b.trans (congrFun abi 20).symm
  · exact sp.trans (congrFun abi 2).symm
  · exact row.trans (congrFun abi 8).symm
  · exact func.trans (congrFun abi 18).symm

#print axioms first_call
#print axioms capacity_reject

/-- Neither call spills farther than 52 bytes below the incoming SP.
    Use wrapping arithmetic just as for the actual addresses. -/
def offStack (sp p : W) := ∀ delta : W, 0xffffffcc ≤ delta → p ≠ sp + delta

private theorem surviveWords (p : W) (safe : offStack (r 2) p) :
    wordsFrame r m p = m p := by
  unfold offStack at safe
  simp (disch := decide) [wordsFrame, putMem, BitVec.add_assoc, safe]

private theorem surviveTable (p : W) (safe : offStack (r 2) p) :
    tableFrame r m p = m p := by
  unfold offStack at safe
  simp (disch := decide) [tableFrame, putMem, BitVec.add_assoc, safe]

private theorem both (t : R) (sp : t 2 = r 2) (p : W) (safe : offStack (r 2) p) :
    tableFrame t (wordsFrame (wordsArgs r m) m) p = m p := by
  rw [surviveTable _ _ _ (sp.symm ▸ safe), surviveWords (wordsArgs r m) m p safe]

@[local simp] private theorem at12b2 : CPU.run (n+1) ⟨0x403812b2, r, m⟩ =
    CPU.run n ⟨if (r 10 == 0) == true then 0x403812e0 else 0x403812b4, r, m⟩ := by decode_step

private theorem missExit (link : r 1 = 0x403812b2)
    (valid : tableFrame r m (r 11) ≠ 0xffffffff)
    (miss : version (tableFrame r m) (tableFrame r m (r 10 + 20) + 1408) <
      version (tableFrame r m) (r 10) ∨
      excluded (tableFrame r m) (r 10)) :
    ∃ fuel, (CPU.run fuel ⟨0x40381494, r, m⟩).map exitState =
      some (0x403812e0, 0, saved r, tableFrame r m) := by
  have found : ∃ k, (CPU.run k ⟨0x40381494, r, m⟩).map exitState =
      some (target (r 1) 0, 0, saved r, tableFrame r m) := by
    rcases miss with old | empty
    · exact ⟨43, alone_stale r m valid old⟩
    · exact alone_excluded r m valid empty
  obtain ⟨k, exit⟩ := found
  refine ⟨1+k, ?_⟩
  cases h : CPU.run k ⟨0x40381494, r, m⟩ with
  | none => simp [h] at exit
  | some s =>
    have ret : target 0x403812b2#32 0 = 0x403812b2 := by decide
    simp [h, exitState, link, ret] at exit
    obtain ⟨pc, result, preserved, mem⟩ := exit
    rw [run_join k 1 h]
    cases s
    simp at pc result preserved mem
    subst_vars
    simp [result, exitState, preserved]

/-- A sufficient separation condition expressed solely over initial
    addresses. Keep the six input words of the lookup and the length
    outside the two callees' spill slots. -/
structure Separate : Prop where
  length : offStack (r 2) (m (r 10 + 12) + 1296)
  key : offStack (r 2) (r 13)
  table : offStack (r 2) (r 10 + 20)
  low : offStack (r 2) (r 10)
  high : offStack (r 2) (r 10 + 4)
  newestLow : offStack (r 2) (m (r 10 + 20) + 1408)
  newestHigh : offStack (r 2) (m (r 10 + 20) + 1408 + 4)

private theorem miss_guard (cap : m (r 12 + 132) < 2097152)
    (length : m (m (r 10 + 12) + 1296) ≤ 16) (sep : Separate r m)
    (valid : m (r 13) ≠ 0xffffffff)
    (stable : ∀ x : Mem, (∀ p, offStack (r 2) p → x p = m p) →
      version x (x (r 10 + 20) + 1408) < version x (r 10) ∨
      excluded x (r 10)) :
    ∃ fuel out, CPU.run fuel ⟨0x40381282, r, m⟩ = some out ∧
      out.pc = 0x403812e0 ∧ out.r 10 = 0 ∧ out.r 2 = r 2 ∧
      ∀ p, offStack (r 2) p → out.m p = m p := by
  have length' := surviveWords (wordsArgs r m) m _ sep.length
  obtain ⟨k, first, t, _, _, _, _, next, ra, walk, key, _, sp, _, _, _, memory⟩ :=
    first_call r m cap (length'.symm ▸ length)
  have kept : ∀ p, offStack (r 2) p → tableFrame t first.m p = m p := by
    rw [memory]
    exact both r m t sp
  have key' : tableFrame t first.m (t 11) ≠ 0xffffffff := by
    rw [key, kept _ sep.key]
    exact valid
  have miss := stable _ kept
  rw [← walk] at miss
  obtain ⟨steps, exit⟩ := missExit t first.m ra key' miss
  cases h : CPU.run steps ⟨0x40381494, t, first.m⟩ with
  | none => simp [h] at exit
  | some s =>
    simp only [h, Option.map_some, Option.some.injEq, exitState, Prod.mk.injEq] at exit
    obtain ⟨pc, result, preserved, mem⟩ := exit
    refine ⟨steps+(6+k+10), s, ?_, pc, result, ?_, ?_⟩
    · rw [run_join _ _ next]
      exact h
    · simp [saved] at preserved
      exact preserved.1.trans sp
    · rw [mem]
      exact kept

/-- From the linked capacity test all the way to rejection, including
    both actual calls. Every hypothesis is about the initial state. -/
theorem stale_guard (cap : m (r 12 + 132) < 2097152)
    (length : m (m (r 10 + 12) + 1296) ≤ 16) (sep : Separate r m)
    (valid : m (r 13) ≠ 0xffffffff)
    (old : version m (m (r 10 + 20) + 1408) < version m (r 10)) :
    ∃ fuel out, CPU.run fuel ⟨0x40381282, r, m⟩ = some out ∧
      out.pc = 0x403812e0 ∧ out.r 10 = 0 ∧ out.r 2 = r 2 ∧
      ∀ p, offStack (r 2) p → out.m p = m p := by
  apply miss_guard r m cap length sep valid
  intro x kept
  left
  rw [kept _ sep.table]
  unfold version
  rw [kept _ sep.low, kept _ sep.high, kept _ sep.newestLow, kept _ sep.newestHigh]
  exact old

/-- In addition to the common caller inputs, protect the bucket count
    and all active bucket heads from overlap with either stack frame. -/
structure BucketsSeparate (p : W) : Prop where
  count : offStack (r 2) (p + 1416)
  heads : ∀ i, i ≤ bucketMask m p → offStack (r 2) ((i <<< 2) + p + 1152)

theorem empty_guard (cap : m (r 12 + 132) < 2097152)
    (length : m (m (r 10 + 12) + 1296) ≤ 16) (sep : Separate r m)
    (valid : m (r 13) ≠ 0xffffffff)
    (buckets : BucketsSeparate r m (m (r 10 + 20)))
    (empty : emptyTable m (m (r 10 + 20))) :
    ∃ fuel out, CPU.run fuel ⟨0x40381282, r, m⟩ = some out ∧
      out.pc = 0x403812e0 ∧ out.r 10 = 0 ∧ out.r 2 = r 2 ∧
      ∀ p, offStack (r 2) p → out.m p = m p := by
  apply miss_guard r m cap length sep valid
  intro x kept
  right
  apply empty_excluded
  rw [kept _ sep.table]
  have mask : bucketMask x (m (r 10 + 20)) = bucketMask m (m (r 10 + 20)) := by
    unfold bucketMask
    rw [kept _ buckets.count]
  unfold emptyTable
  rw [mask]
  refine ⟨empty.1, fun i hi => ?_⟩
  unfold head
  rw [kept _ (buckets.heads i hi)]
  exact empty.2 i hi

theorem excluded_guard (cap : m (r 12 + 132) < 2097152)
    (length : m (m (r 10 + 12) + 1296) ≤ 16) (sep : Separate r m)
    (valid : m (r 13) ≠ 0xffffffff)
    (buckets : BucketsSeparate r m (m (r 10 + 20)))
    (separateBound : offStack (r 2) (m (r 10 + 20) + 1424))
    (miss : excluded m (r 10)) :
    ∃ fuel out, CPU.run fuel ⟨0x40381282, r, m⟩ = some out ∧
      out.pc = 0x403812e0 ∧ out.r 10 = 0 ∧ out.r 2 = r 2 ∧
      ∀ p, offStack (r 2) p → out.m p = m p := by
  apply miss_guard r m cap length sep valid
  intro x kept
  right
  dsimp only [excluded]
  rw [kept _ sep.table]
  have mask : bucketMask x (m (r 10 + 20)) = bucketMask m (m (r 10 + 20)) := by
    unfold bucketMask
    rw [kept _ buckets.count]
  have same : cutoff x (r 10) = cutoff m (r 10) := by
    unfold cutoff
    rw [kept _ sep.table]
    dsimp only
    unfold version
    rw [kept _ sep.low, kept _ sep.high, kept _ sep.newestLow, kept _ sep.newestHigh,
        kept _ separateBound]
  rw [mask, same]
  refine ⟨miss.1, fun i hi => ?_⟩
  unfold head
  rw [kept _ (buckets.heads i hi)]
  exact miss.2 i hi

#print axioms excluded_guard
#print axioms stale_guard
#print axioms empty_guard
end ShapeEdges
