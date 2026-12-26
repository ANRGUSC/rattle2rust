import TranslateV2
import BvKernel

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
theorem bifw {α} (c : Bool) (a b : α) : (if c = true then a else b) = bif c then a else b := by cases c <;> rfl
theorem bAdd (x y : W) : bin .add x y = x + y := rfl
theorem bSub (x y : W) : bin .sub x y = x - y := rfl
theorem bMul (x y : W) : bin .mul x y = x * y := rfl
theorem bXor (x y : W) : bin .xor x y = x ^^^ y := rfl
theorem bAnd (x y : W) : bin .band x y = x &&& y := rfl
theorem bOr (x y : W) : bin .bor x y = x ||| y := rfl
theorem bShl (x y : W) : bin .shl x y = x <<< (y &&& 31#32) := BVK.shl_toNat_mod x y
theorem bShr (x y : W) : bin .shr x y = x >>> (y &&& 31#32) := BVK.shr_toNat_mod x y
theorem bSra (x y : W) : bin .sra x y = x.sshiftRight' (y &&& 31#32) := BVK.sshr_toNat_mod x y
theorem bSltu (x y : W) : bin .sltu x y = bif x.ult y then 1#32 else 0#32 := by
  simp only [bin, BitVec.ult, BitVec.lt_def]; by_cases h : x.toNat < y.toNat <;> simp [h]
theorem bSlt (x y : W) : bin .slt x y = bif x.slt y then 1#32 else 0#32 := bifw _ _ _
/-- The high word of an unsigned product. -/
def mulhu (x y : W) : W := (x.zeroExtend 64 * y.zeroExtend 64).extractLsb' 32 32
theorem bMulhu (x y : W) : bin .mulhu x y = mulhu x y := rfl
theorem mulhu_toNat (x y : W) : (mulhu x y).toNat = x.toNat * y.toNat / 4294967296 := by
  have hx := x.isLt; have hy := y.isLt
  have h : x.toNat * y.toNat < 2^32 * 2^32 := Nat.mul_lt_mul'' hx hy
  simp only [mulhu, BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := x.toNat * y.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
theorem bMulh (x y : W) : bin .mulh x y = (x.signExtend 64 * y.signExtend 64).extractLsb' 32 32 := rfl
theorem bMulhsu (x y : W) : bin .mulhsu x y = (x.signExtend 64 * y.zeroExtend 64).extractLsb' 32 32 := rfl
theorem bDivu (x y : W) : bin .divu x y = bif y == 0#32 then 0xffffffff#32 else x / y := bifw _ _ _
theorem bRemu (x y : W) : bin .remu x y = bif y == 0#32 then x else x % y := bifw _ _ _
theorem bDiv (x y : W) : bin .div x y = bif y == 0#32 then 0xffffffff#32 else x.sdiv y := bifw _ _ _
theorem bRem (x y : W) : bin .rem x y = bif y == 0#32 then x else x.srem y := bifw _ _ _
theorem cEq (x y : W) : cmp .eq x y = (x == y) := rfl
theorem cNe (x y : W) : cmp .ne x y = !(x == y) := rfl
theorem cLt (x y : W) : cmp .lt x y = x.slt y := rfl
theorem cGe (x y : W) : cmp .ge x y = !x.slt y := rfl
theorem cLtu (x y : W) : cmp .ltu x y = x.ult y := rfl
theorem cGeu (x y : W) : cmp .geu x y = y.ule x := rfl
theorem umodPow (x : W) : x % 16#32 = x &&& 15#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod _ 4).symm

theorem shl32 (a b : W) : a <<< (b.toNat % 32) = a <<< (b &&& 31#32) := BVK.shl_toNat_mod a b
theorem shr32 (a b : W) : a >>> (b.toNat % 32) = a >>> (b &&& 31#32) := BVK.shr_toNat_mod a b

/-- Compilers clear high bits with a pair of shifts. -/
theorem clearHigh (x : W) (k : Nat) : x <<< k >>> k = x &&& (4294967295#32 >>> k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (4294967295#32 : W) = BitVec.allOnes 32 := rfl
  simp only [h1, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_allOnes]
  by_cases h : k + i < 32 <;> simp [h]

/-- Unfold both total expressions to plain bit-vector operations on registers. -/
macro "mir_unfold" "[" ids:ident,* "]" : tactic => `(tactic|
  (simp only [$[$ids:ident],*, TE.eval, TBin.run, TCmp.run, TShift.run, regInputs, BitVec.setWidth_eq,
    amount32, amount32', amountLt, amountLt', cInput, cLit, cOp, cIte, bAdd, bSub, bMul, bXor, bAnd, bOr, bShl, bShr, bSra, bSltu, bSlt,
    bMulhu, bMulh, bMulhsu, bDivu, bRemu, bDiv, bRem, cEq, cNe, cLt, cGe, cLtu, cGeu, Nat.add_zero, Nat.reduceAdd,
    num_true, BitVec.reduceToInt, Int.reduceMod, Int.reduceToNat, Int.cast_ofNat_Int,
    BitVec.reduceToNat, Nat.reduceMod]
   try simp only [shl32, shr32]
   try simp only [BitVec.zero_add, BitVec.add_zero, BitVec.sub_self, BitVec.sub_zero, BitVec.reduceAdd, BitVec.reduceSub,
    BitVec.reduceXOr, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot, BitVec.reduceMul, BitVec.reduceULT,
    BitVec.reduceULE, BitVec.reduceShiftLeft, BitVec.reduceUShiftRight, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftRight, clearHigh, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false,
    Bool.true_and, Bool.and_true, umodPow]))

/-! Linear arithmetic, for constant divisors and clamps. -/
theorem toNat_mask (x : W) (k : Nat) (h : k ≤ 32) : (x &&& (BitVec.ofNat 32 (2^k-1))).toNat = x.toNat % 2^k := by
  have : 2^k ≤ 2^32 := Nat.pow_le_pow_right (by decide) h
  have p := Nat.two_pow_pos k
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
theorem m1 (x : W) : (x &&& 1#32).toNat = x.toNat % 2 := toNat_mask x 1 (by decide)
theorem m8 (x : W) : (x &&& 255#32).toNat = x.toNat % 256 := toNat_mask x 8 (by decide)
theorem m10 (x : W) : (x &&& 1023#32).toNat = x.toNat % 1024 := toNat_mask x 10 (by decide)
theorem m12 (x : W) : (x &&& 4095#32).toNat = x.toNat % 4096 := toNat_mask x 12 (by decide)
theorem m16 (x : W) : (x &&& 65535#32).toNat = x.toNat % 65536 := toNat_mask x 16 (by decide)
theorem bToNat (c : Bool) (a b : W) : (bif c then a else b).toNat = if c = true then a.toNat else b.toNat := by
  cases c <;> rfl
theorem bTrue (c a b : Bool) : ((bif c then a else b) = true) = if c = true then a = true else b = true := by
  cases c <;> rfl

macro "mir_arith" : tactic => `(tactic|
  ((try apply BitVec.eq_of_toNat_eq)
   simp only [BitVec.uaddOverflow, BitVec.usubOverflow, BitVec.umulOverflow, BitVec.ult, BitVec.ule, bToNat, bTrue,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne, ne_eq,
    BitVec.toNat_eq, BitVec.lt_def, BitVec.le_def, m1, m8, m10, m12, m16, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
    BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow, Nat.reduceMod, Nat.shiftRight_eq_div_pow, BitVec.toNat_ushiftRight,
    BitVec.ushiftRight_eq', mulhu_toNat]
   first | omega | (repeat' split) <;> omega))

set_option linter.unusedSimpArgs false

macro "mir_total" nf:ident : tactic => `(tactic|
  first | rfl | (mir_unfold [$nf]; first | done | rfl | mir_arith | (try unfold mulhu) <;> bv_kernel))

macro "mir_equal" cert:ident nf:ident : tactic => `(tactic|
  (mir_unfold [$cert, $nf]
   first | done | rfl | ac_rfl | mir_arith | bv_kernel | bv_kernel_ac))
end Campaign8.Mir
