-- RV32IMC. ELF SHA-256 02d4350de4b8e0bb6c3e03c33fdc070a2d17817c70398e74b7e5f16bb3d46878  file offset 4096
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace Cert_has_flag_rv32imc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .half 0x89 0xc5,
    .full (0x33, 0x55, 0xb5, 0x02),
    .half 0x05 0x89,
    .half 0x82 0x80,
    .half 0x01 0x45,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 beq 11, 0, 10 -/ (2, fun s => C.choose s 2 10 ((read s 11) = (read s 0))),
    /- 42010002 divu 10, 10, 11 -/ (4, fun s => C.data 4 s (setReg s 10 (if (read s 11) = 0 then modulus-1 else (read s 10) / (read s 11)))),
    /- 42010006 andi 10, 10, 1 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) &&& unsigned 1))),
    /- 42010008 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)),
    /- 4201000a addi 10, 0, 0 -/ (2, fun s => C.data 2 s (setReg s 10 (addImm (read s 0) 0))),
    /- 4201000c jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(2, .beq 11 0 10), (4, .divu 10 10 11), (2, .andi 10 10 1), (2, .jalr 0 1 0), (2, .addi 10 0 0), (2, .jalr 0 1 0)]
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
  if (mask y) = 0 then
    let a0 := mask (addImm 0 0)
    a0
  else
    let a0 := mask (if (mask y) = 0 then modulus-1 else (mask x) / (mask y))
    let a0 := mask (a0 &&& unsigned 1)
    a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    if (mask y) = 0 then
      let a0 := mask (mask (addImm 0 0))
      a0
    else
      let a0 := mask (mask (if (mask y) = 0 then modulus-1 else (mask x) / (mask y)))
      let a0 := mask (mask (a0 &&& unsigned 1))
      a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  refine ⟨6, ?_⟩
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  by_cases h0 : (mask y) = 0
  · rw [ite_eq_left h0]
    let s1 : State := {s0 with pc := 0x4201000a}
    rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by change some (if (mask y) = 0 then branch s0 10 else C.fall 2 s0) = _; rw [ite_eq_left h0, C.taken s0 1107361792 10 1107361802 rfl rfl]) (by decide)]
    let s2 : State := C.fall 2 (write s1 10 (addImm 0 0))
    rw [C.advance 0x4201000a s2 rfl rfl (by decide) (by rfl) (by decide)]
    let s3 : State := {s2 with pc := 0}
    rw [C.advance 0x4201000c s3 rfl rfl (by decide) (by exact C.ret_zero s2 2 rfl) (by decide)]
    rfl
  · rw [ite_eq_right h0]
    let s1 : State := C.fall 2 s0
    rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by change some (if (mask y) = 0 then branch s0 10 else C.fall 2 s0) = _; rw [ite_eq_right h0]) (by decide)]
    let s2 : State := C.fall 4 (write s1 10 (if (mask y) = 0 then modulus-1 else (mask x) / (mask y)))
    rw [C.advance 0x42010002 s2 rfl rfl (by decide) (by rfl) (by decide)]
    let s3 : State := C.fall 2 (write s2 10 ((mask (mask (if (mask y) = 0 then modulus-1 else (mask x) / (mask y)))) &&& unsigned 1))
    rw [C.advance 0x42010006 s3 rfl rfl (by decide) (by rfl) (by decide)]
    let s4 : State := {s3 with pc := 0}
    rw [C.advance 0x42010008 s4 rfl rfl (by decide) (by exact C.ret_zero s3 2 rfl) (by decide)]
    rfl

end Cert_has_flag_rv32imc

#print axioms Cert_has_flag_rv32imc.correspondence
#print axioms Cert_has_flag_rv32imc.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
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

namespace Cert_has_flag_rv32imc
def source (x y z : WordR) : Nat := (if (((x.val / y.val) % 2) = 1) then 1 else 0)
theorem inhabited : ∃ x y z : WordR, (0 < y.val) := by
  exact ⟨⟨0, by decide⟩, ⟨2147483648, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (0 < y.val)) :
    C.Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, if_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (0 < y.val)) :
    ∃ v, C.Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v = (if x.val / y.val % 2 = 1 then 1 else 0))) := by
  refine ⟨source x y z, application x y z s h0, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_has_flag_rv32imc
