import DivMagic
import EvalRules
/-! Small positive and negative controls for the kernel-only tactics. -/
namespace Campaign8.Controls

theorem adder (x y : BitVec 32) : (x &&& y) + (x ||| y) = x + y := by bv_kernel
theorem barrel (x y : BitVec 32) : (x <<< y) >>> y = x &&& ((0xffffffff#32 <<< y) >>> y) := by bv_kernel
theorem signedShift (x : BitVec 32) : (x <<< 24#32).sshiftRight' 24#32 = (x.setWidth 8).signExtend 32 := by bv_kernel
theorem products (x y z : BitVec 32) : (x + y) * z = z * (y + x) := by bv_kernel
theorem lanes (x y : BitVec 4) : (x.zeroExtend 8 * y.zeroExtend 8) ≤ 225#8 := by bv_kernel
theorem division (x : BitVec 32) :
    BVK.mulhu (x &&& 65535#32) 3435973837#32 >>> 2#32 = (x &&& 65535#32) / 5#32 := by bv_kernel_div
theorem remainder (x : BitVec 32) (h : x < 17#32) :
    (x + 1#32) % 17#32 = if x = 16#32 then 0#32 else x + 1#32 := by bv_kernel_div

-- false statements are refused, also when a product or a quotient is opaque
example : True := by
  fail_if_success have : ∀ x y : BitVec 32, x - y = y - x := by intros; bv_kernel
  fail_if_success have : ∀ x : BitVec 32, (x <<< 1#32) >>> 1#32 = x := by intros; bv_kernel
  fail_if_success have : ∀ x y : BitVec 8, x * y = x * x := by intros; bv_kernel
  fail_if_success have : ∀ x : BitVec 32, x / 3#32 = x / 5#32 := by intros; bv_kernel_div
  trivial

-- a certificate that selects a clause the blaster does not emit is rejected by evaluation
example : BVK.check 0 1 8 [] (.const true) (.leaf 0 0 [1]) = false := by decide +kernel

-- machine semantics of the added instructions at their corner cases
open Campaign6 in
example : bin .div 5 0 = 0xffffffff ∧ bin .rem 5 0 = 5 ∧ bin .div 0x80000000 0xffffffff = 0x80000000 ∧
    bin .rem 0x80000000 0xffffffff = 0 ∧ bin .divu 7 0 = 0xffffffff ∧ bin .remu 7 0 = 7 ∧
    bin .mulh 0xffffffff 0xffffffff = 0 ∧ bin .mulhu 0xffffffff 0xffffffff = 0xfffffffe ∧
    bin .mulhsu 0xffffffff 0xffffffff = 0xffffffff ∧ bin .sra 0x80000000 31 = 0xffffffff ∧
    bin .slt 0xffffffff 0 = 1 ∧ bin .sltu 0xffffffff 0 = 0 ∧ cmp .lt 0xffffffff 0 = true ∧
    cmp .ge 0xffffffff 0 = false := by decide +kernel

#print axioms adder
#print axioms barrel
#print axioms signedShift
#print axioms products
#print axioms lanes
#print axioms division
#print axioms remainder
end Campaign8.Controls
