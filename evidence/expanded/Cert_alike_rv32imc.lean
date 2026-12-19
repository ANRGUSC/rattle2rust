-- RV32IMC. ELF SHA-256 af782ef10da0bff34edd4f8d7fb88ef7bbeed6e74c6dbd107cf2c592b3570fd2  file offset 4096
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace Cert_alike_rv32imc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .half 0x2d 0x8d,
    .full (0x13, 0x45, 0x15, 0x00),
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 xor 10, 10, 11 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) ^^^ (read s 11)))),
    /- 42010002 xori 10, 10, 1 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 10) ^^^ unsigned 1))),
    /- 42010006 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(2, .xor 10 10 11), (4, .xori 10 10 1), (2, .jalr 0 1 0)]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.specialize checked]
  rfl

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a0 := mask ((mask x) ^^^ (mask y))
  let a0 := mask (a0 ^^^ unsigned 1)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask ((mask x) ^^^ (mask y)))
    let a0 := mask (mask (a0 ^^^ unsigned 1))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  refine ⟨3, ?_⟩
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := C.fall 2 (write s0 10 ((mask x) ^^^ (mask y)))
  rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by rfl) (by decide)]
  let s2 : State := C.fall 4 (write s1 10 ((mask (mask ((mask x) ^^^ (mask y)))) ^^^ unsigned 1))
  rw [C.advance 0x42010002 s2 rfl rfl (by decide) (by rfl) (by decide)]
  let s3 : State := {s2 with pc := 0}
  rw [C.advance 0x42010006 s3 rfl rfl (by decide) (by exact C.ret_zero s2 2 rfl) (by decide)]
  rfl

end Cert_alike_rv32imc

#print axioms Cert_alike_rv32imc.correspondence
#print axioms Cert_alike_rv32imc.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatSub (x : WordR) (k : Nat) (hk : k < 2^32) :
    let v := mask (addImm x.val (-(k:Int)))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - k := by
  dsimp only
  have hv : mask (addImm x.val (-(k:Int))) = if x.val < k then (2^32 + x.val - k) else x.val - k := by
    simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
    split <;> split <;> omega
  rw [hv]
  split
  · rw [if_pos (by omega : x.val < 2^32 + x.val - k)]
    change mask (0 &&& _) = _
    rw [Nat.zero_and, show x.val - k = 0 by omega]; rfl
  · rw [if_neg (by omega : ¬x.val < x.val - k)]
    exact fullMask ⟨x.val - k, by omega⟩
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_alike_rv32imc
def source (x y z : WordR) : Nat := (if (if (x.val = 1) then (y.val = 1) else (¬ (y.val = 1))) then 1 else 0)
theorem inhabited : ∃ x y z : WordR, (x.val < 2) ∧ (y.val < 2) := by
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (x.val < 2)) (h1 : (y.val < 2)) :
    C.Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (have hx : x.val = 0 ∨ x.val = 1 := by omega
             have hy : y.val = 0 ∨ y.val = 1 := by omega
             rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx, hy] <;> decide +kernel)
          | (apply rSatSub <;> decide)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (x.val < 2)) (h1 : (y.val < 2)) :
    ∃ v, C.Correct image (enter image.entry x.val y.val z.val s) v ∧ (((v = 1) ↔ (if (x.val = 1) then (y.val = 1) else ¬ (y.val = 1)))) := by
  refine ⟨source x y z, application x y z s h0 h1, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_alike_rv32imc
