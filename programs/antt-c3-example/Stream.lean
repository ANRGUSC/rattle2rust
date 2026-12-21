import Lean
import Machine
import Parsed
import Source

namespace Weighted

-- The exported natural number type and its recursive operations are
-- generated from std.Nat. Relate them to the arithmetic used for the result.
abbrev N := Antt.dstd_2e_Nat_2e__2115_
noncomputable abbrev antPlus := Antt.dstd_2e_Nat_2e__25cc__2b__25cc_
noncomputable abbrev antTimes := Antt.dstd_2e_Nat_2e__25cc__2a__25cc_

def encode : Nat → N
  | 0 => .dstd_2e_Nat_2e_zero
  | n+1 => .dstd_2e_Nat_2e_suc (encode n)

def value : N → Nat
  | .dstd_2e_Nat_2e_zero => 0
  | .dstd_2e_Nat_2e_suc n => value n + 1

theorem encode_value (n : N) : encode (value n) = n := by
  induction n <;> simp_all [encode, value]

theorem value_encode (n : Nat) : value (encode n) = n := by
  induction n <;> simp_all [encode, value]

theorem add_value (a b : N) : value (antPlus a b) = value a + value b := by
  induction b with
  | dstd_2e_Nat_2e_zero => rfl
  | dstd_2e_Nat_2e_suc b ih => exact congrArg Nat.succ ih

theorem mul_value (a b : N) : value (antTimes a b) = value a * value b := by
  induction b with
  | dstd_2e_Nat_2e_zero => rfl
  | dstd_2e_Nat_2e_suc b ih =>
    change value (antPlus (antTimes a b) a) = value a * value b + value a
    rw [add_value, ih]

theorem distribute (a b c : Nat) : (a + b) * c = a * c + b * c := by
  have h := congrArg value (Antt.dstd_2e_Nat_2e_add_2d_mul (encode a) (encode b) (encode c))
  change value (antTimes (antPlus _ _) _) = value (antPlus (antTimes _ _) (antTimes _ _)) at h
  simpa only [add_value, mul_value, value_encode] using h

theorem regroup (a b c : Nat) : a + b + c = a + (b + c) := by
  have h := congrArg value (Antt.dstd_2e_Nat_2e_add_5f_assoc (encode a) (encode b) (encode c))
  change value (antPlus (antPlus _ _) _) = value (antPlus _ (antPlus _ _)) at h
  simpa only [add_value, value_encode] using h

structure Reading where
  left : Word
  right : Word
  ticks : Word

def contribution (s : Reading) : Nat :=
  s.left.toNat * s.ticks.toNat + s.right.toNat * s.ticks.toNat

def accumulate (total : Word) (s : Reading) (r : Registers) : Option Word := do
  let (_, first) ← call weightCode
    (put (put (put r 10 s.left) 11 s.right) 12 s.ticks)
  let (_, second) ← call advanceCode (put (put first 11 (first 10)) 10 total)
  return second 10

theorem matches_parsed (total : Word) (s : Reading) (r : Registers) :
    accumulate total s r = some (advance total (weighted s.left s.right s.ticks)) := by
  unfold accumulate
  rw [(execute _).1]
  simp only [(execute _).2]
  rfl

theorem one_reading (total : Nat) (s : Reading) (r : Registers) :
    accumulate (BitVec.ofNat 32 total) s r =
      some (BitVec.ofNat 32 (total + contribution s)) := by
  rw [matches_parsed]
  change some (BitVec.ofNat 32 total + (s.left + s.right) * s.ticks) = _
  unfold contribution
  rw [← distribute s.left.toNat s.right.toNat s.ticks.toNat]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

-- The ABI loads, loop control and peripheral accesses are outside the kernel.
-- Each call can start with different unrelated registers.
def stream (r : Nat → Registers) : List Reading → Word → Option Word
  | [], total => some total
  | s :: ss, total => do
    let next ← accumulate total s (r ss.length)
    stream r ss next

theorem all_streams (r : Nat → Registers) (ss : List Reading) (total : Nat) :
    stream r ss (BitVec.ofNat 32 total) =
      some (BitVec.ofNat 32 (total + (ss.map contribution).sum)) := by
  induction ss generalizing total with
  | nil => rfl
  | cons s ss ih =>
    rw [stream, one_reading]
    change stream r ss (BitVec.ofNat 32 (total + contribution s)) = _
    rw [ih, regroup]
    rfl

theorem no_wrap (r : Nat → Registers) (ss : List Reading) (total : Nat)
    (h : total + (ss.map contribution).sum < 2^32) :
    (stream r ss (BitVec.ofNat 32 total)).map BitVec.toNat =
      some (total + (ss.map contribution).sum) := by
  rw [all_streams]
  simp only [Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

-- No-wrap is also necessary. There is no exact natural-number interpretation
-- of a 32-bit result after the mathematical integral leaves this interval.
theorem exact_iff (r : Nat → Registers) (ss : List Reading) (total : Nat) :
    (stream r ss (BitVec.ofNat 32 total)).map BitVec.toNat =
      some (total + (ss.map contribution).sum) ↔
    total + (ss.map contribution).sum < 2^32 := by
  refine ⟨fun h => ?_, no_wrap r ss total⟩
  rw [all_streams, Option.map_some, BitVec.toNat_ofNat] at h
  rw [← Option.some.inj h]
  exact Nat.mod_lt _ (by decide)

-- DMA buffers can be processed in any pair of consecutive batches, even
-- with different scratch registers and with wraparound at the join.
theorem split_stream (r₁ r₂ r₃ : Nat → Registers) (xs ys : List Reading) (total : Nat) :
    (stream r₁ xs (BitVec.ofNat 32 total)).bind (stream r₂ ys) =
      stream r₃ (xs ++ ys) (BitVec.ofNat 32 total) := by
  rw [all_streams, all_streams]
  change stream r₂ ys (BitVec.ofNat 32 (total + (xs.map contribution).sum)) = _
  rw [all_streams, List.map_append, List.sum_append, regroup]

#print axioms exact_iff
#print axioms split_stream
#print axioms encode_value
#print axioms value_encode
#print axioms add_value
#print axioms mul_value
#print axioms distribute
#print axioms regroup
#print axioms matches_parsed
#print axioms one_reading
#print axioms all_streams
#print axioms no_wrap
end Weighted

-- Pin the proof path from both imported laws to the stream theorem.
-- A successful replacement proof with the same type would fail this check.
open Lean Weighted in
run_cmd do
  let env ← getEnv
  for (name, dependency) in [
      (``matches_parsed, ``execute),
      (``one_reading, ``matches_parsed),
      (``one_reading, ``distribute),
      (``distribute, ``Antt.dstd_2e_Nat_2e_add_2d_mul),
      (``all_streams, ``one_reading),
      (``all_streams, ``regroup),
      (``regroup, ``Antt.dstd_2e_Nat_2e_add_5f_assoc),
      (``no_wrap, ``all_streams),
      (``exact_iff, ``no_wrap),
      (``split_stream, ``all_streams)] do
    let some decl := env.find? name | throwError "missing {name}"
    let some body := decl.value? true | throwError "no proof body for {name}"
    unless body.getUsedConstants.contains dependency do
      throwError "missing reference {name} to {dependency}"
  logInfo "Verified weighted stream references"

-- With original Path definitions, the translator labels laws "definition".
-- Check the propositions and their references under the actual Lean environment.
open Lean Meta in
run_meta do
  let env ← getEnv
  let paths := [``Antt.dstd_2e_Path_2e__25cc__2261__25cc_, ``Antt.dstd_2e_Path_2e_refl,
                ``Antt.dstd_2e_Path_2e_sym, ``Antt.dstd_2e_Path_2e__25cc__2219__25cc_,
                ``Antt.dstd_2e_Path_2e_ap]
  let mut missing := paths
  for n in [``Antt.dstd_2e_Nat_2e_zero_2d_add, ``Antt.dstd_2e_Nat_2e_suc_2d_add,
            ``Antt.dstd_2e_Nat_2e_add_5f_assoc, ``Antt.dstd_2e_Nat_2e_add_5f_comm,
            ``Antt.dstd_2e_Nat_2e_zero_2d_mul, ``Antt.dstd_2e_Nat_2e_suc_2d_mul,
            ``Antt.dstd_2e_Nat_2e_mul_5f_comm, ``Antt.dstd_2e_Nat_2e_mul_2d_add,
            ``Antt.dstd_2e_Nat_2e_add_2d_mul] do
    let some info := env.find? n | throwError "missing law {n}"
    unless ← isProp info.type do throwError "not a proposition {n}"
    let some body := info.value? true | throwError "missing proof {n}"
    unless paths.any body.getUsedConstants.contains do
      throwError "no original path reference in {n}"
    missing := missing.filter fun path => !body.getUsedConstants.contains path
  unless missing.isEmpty do throwError "unused path definitions {missing}"
  logInfo "Checked nine arithmetic law types"
