open Machine.RiscV RV2Lean
abbrev W := Fin (2^32)

theorem unmask (x : W) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

theorem fieldMath (x : W) (d w : Nat) :
    mask (mask (x.val / d) &&& (2^w - 1)) = (x.val / d) % 2^w := by
  have h := Nat.lt_of_le_of_lt (Nat.div_le_self x.val d) x.isLt
  rw [show mask (x.val / d) = x.val / d from Nat.mod_eq_of_lt h,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) h)

theorem pairShift (x : W) (a d k : Nat) (ha : 0 < a) (h : d * a * k = 2^32) :
    mask (mask (mask x.val * a) / (d * a)) = (x.val / d) % k := by
  rw [unmask]
  change ((x.val * a) % (2^32) / (d * a)) % (2^32) = _
  have cut := Nat.mod_mul_right_div_self (x.val * a) (d * a) k
  rw [h, Nat.mul_div_mul_right _ _ ha] at cut
  rw [cut]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)) x.isLt)

theorem highBits (x : W) (d k : Nat) (h : d*k = 2^32) :
    mask (mask x.val / d) = (x.val / d) % k := by
  rw [unmask, show mask (x.val / d) = x.val / d from
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
  rw [← Nat.mod_mul_right_div_self, h, Nat.mod_eq_of_lt x.isLt]

theorem lowBits (x : W) (w : Nat) :
    mask (mask x.val &&& (2^w - 1)) = (x.val / 1) % 2^w := by
  simpa only [Nat.div_one] using fieldMath x 1 w

namespace Shift
def plan (a b : Nat) : Plan := [
    fun s => setReg s 10 ((read s 10) * a),
    fun s => setReg s 10 ((read s 10) / b),
    fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

def scalar (a b : Nat) (x y z : Nat) : Nat :=
  let a0 := mask ((mask x) * a)
  let a0 := mask (a0 / b)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem verified (a b : Nat) (image : Image)
    (hb : image.base = 0x80010000) (he : image.entry = 0x80010000)
    (valid : Valid image (plan a b)) (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar a b x y z) := by
  have expansion : scalar a b x y z = (
    let a0 := mask (mask ((mask x) * a))
    let a0 := mask (mask (a0 / b))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 3)
  rw [specialize valid, hb, he]
  let s0 := enter 0x80010000 x y z s
  let s1 : State := next (write s0 10 ((mask x) * a))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := next (write s1 10 ((mask (mask ((mask x) * a))) / b))
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
  let s3 : State := {s2 with pc := 0}
  rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by exact ret_zero s2 rfl)]
  rfl

end Shift

namespace Shiftc
def plan (a b : Nat) : C.Plan := [
    (2, fun s => C.data 2 s (setReg s 10 ((read s 10) * a))),
    (2, fun s => C.data 2 s (setReg s 10 ((read s 10) / b))),
    (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

def scalar (a b : Nat) (x y z : Nat) : Nat :=
  let a0 := mask ((mask x) * a)
  let a0 := mask (a0 / b)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem verified (a b : Nat) (image : C.Image)
    (hb : image.base = 0x42010000) (he : image.entry = 0x42010000)
    (valid : C.Valid image (plan a b)) (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar a b x y z) := by
  have expansion : scalar a b x y z = (
    let a0 := mask (mask ((mask x) * a))
    let a0 := mask (mask (a0 / b))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  refine ⟨3, ?_⟩
  rw [C.specialize valid, hb, he]
  let s0 := enter 0x42010000 x y z s
  let s1 : State := C.fall 2 (write s0 10 ((mask x) * a))
  rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by rfl) (by decide)]
  let s2 : State := C.fall 2 (write s1 10 ((mask (mask ((mask x) * a))) / b))
  rw [C.advance 0x42010002 s2 rfl rfl (by decide) (by rfl) (by decide)]
  let s3 : State := {s2 with pc := 0}
  rw [C.advance 0x42010004 s3 rfl rfl (by decide) (by exact C.ret_zero s2 2 rfl) (by decide)]
  rfl

end Shiftc
