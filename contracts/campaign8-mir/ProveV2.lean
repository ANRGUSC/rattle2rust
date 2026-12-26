import TranslateV2

/-! Tactics for the two per-program obligations. They only search: Lean's
kernel checks the resulting proofs, and the evaluator audits their axioms. -/
namespace Campaign8.Mir
open Campaign6

open Lean Elab Tactic Meta in
/-- Close `a = b` by `Eq.refl a`, leaving the whole check to the kernel. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← goal.getType)).eq? | throwError "not an equation"
  goal.assign (← mkEqRefl a)

theorem amount32 (b : BitVec 32) (w : Nat) : (num false b % (w : Int)).toNat = b.toNat % w := by
  rw [num_false]; exact_mod_cast Int.toNat_natCast _

theorem amount32' (b : BitVec 32) : (num false b % (32 : Int)).toNat = b.toNat % 32 := amount32 b 32

theorem amountLt (b : BitVec 32) : (decide (0 ≤ num false b ∧ num false b < ((32 : Nat) : Int))) = decide (b < 32#32) := by
  rw [num_false]; congr 1; apply propext; rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega

theorem amountLt' (b : BitVec 32) : (decide (0 ≤ num false b ∧ num false b < (32 : Int))) = decide (b < 32#32) := amountLt b

theorem ifw (c : Bool) (a b : W) : (if c = true then a else b) = bif c then a else b := by cases c <;> rfl

/-! Machine expressions, one constructor at a time, as plain operations. -/
theorem cInput (r : RegFile) (n) : Campaign6.eval r (.input n) = r n := rfl
theorem cLit (r : RegFile) (n) : Campaign6.eval r (.lit n) = n := rfl
theorem cOp (r : RegFile) (op x y) : Campaign6.eval r (.op op x y) = bin op (eval r x) (eval r y) := rfl
theorem cIte (r : RegFile) (c x y a b) : Campaign6.eval r (.ite c x y a b) =
    bif cmp c (eval r x) (eval r y) then eval r a else eval r b := ifw _ _ _
theorem cSltu (x y : W) : bin .sltu x y = bif x.ult y then 1#32 else 0#32 := by
  simp only [bin, BitVec.ult, BitVec.lt_def]; by_cases h : x.toNat < y.toNat <;> simp [h]
theorem cGeu (x y : W) : cmp .geu x y = y.ule x := rfl
theorem cLtu (x y : W) : cmp .ltu x y = x.ult y := rfl

theorem shl32 (a b : W) : a <<< (b.toNat % 32) = a <<< (b &&& 31#32) := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_and]; congr 1; exact (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
theorem shr32 (a b : W) : a >>> (b.toNat % 32) = a >>> (b &&& 31#32) := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_and]; congr 1; exact (Nat.and_two_pow_sub_one_eq_mod _ 5).symm

/-- Unfold both total expressions to plain bit-vector operations on registers. -/
macro "mir_unfold" "[" ids:ident,* "]" : tactic => `(tactic|
  (simp only [$[$ids:ident],*, TE.eval, TBin.run, TCmp.run, TShift.run, regInputs, BitVec.setWidth_eq,
    amount32, amount32', amountLt, amountLt', cInput, cLit, cOp, cIte, cSltu, cGeu, cLtu,
    Campaign6.bin, Campaign6.cmp, Nat.add_zero, Nat.reduceAdd,
    num_true, BitVec.reduceToInt, Int.reduceMod, Int.reduceToNat, Int.cast_ofNat_Int,
    BitVec.reduceToNat, Nat.reduceMod, shl32, shr32]))

set_option linter.unusedSimpArgs false

macro "mir_total" nf:ident : tactic => `(tactic|
  first | rfl | (mir_unfold [$nf]; first | done | rfl | (simp; done) | bv_decide))

macro "mir_equal" cert:ident nf:ident : tactic => `(tactic|
  (mir_unfold [$cert, $nf]
   first | done | rfl | (simp; done) | bv_decide))
end Campaign8.Mir
