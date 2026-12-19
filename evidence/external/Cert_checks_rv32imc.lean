-- RV32IMC. ELF SHA-256 56bc36a07d9aa65ae7868dcc138dd163d7dd50f7bcc4b3d1ea33028caedca713  file offset 4096
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace Cert_checks_rv32imc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .full (0x93, 0x15, 0x15, 0x00),
    .half 0x2e 0x95,
    .half 0x21 0x05,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 slli 11, 10, 1 -/ (4, fun s => C.data 4 s (setReg s 11 ((read s 10) * 2^1))),
    /- 42010004 add 10, 10, 11 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 10) + (read s 11)))),
    /- 42010006 addi 10, 10, 8 -/ (2, fun s => C.data 2 s (setReg s 10 (addImm (read s 10) 8))),
    /- 42010008 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(4, .slli 11 10 1), (2, .add 10 10 11), (2, .addi 10 10 8), (2, .jalr 0 1 0)]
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
  let a1 := mask ((mask x) * 2^1)
  let a0 := mask ((mask x) + a1)
  let a0 := mask (addImm a0 8)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a1 := mask (mask ((mask x) * 2^1))
    let a0 := mask (mask ((mask x) + a1))
    let a0 := mask (mask (addImm a0 8))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  refine ⟨4, ?_⟩
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := C.fall 4 (write s0 11 ((mask x) * 2^1))
  rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by rfl) (by decide)]
  let s2 : State := C.fall 2 (write s1 10 ((mask x) + (mask (mask ((mask x) * 2^1)))))
  rw [C.advance 0x42010004 s2 rfl rfl (by decide) (by rfl) (by decide)]
  let s3 : State := C.fall 2 (write s2 10 (addImm (mask (mask ((mask x) + (mask (mask ((mask x) * 2^1)))))) 8))
  rw [C.advance 0x42010006 s3 rfl rfl (by decide) (by rfl) (by decide)]
  let s4 : State := {s3 with pc := 0}
  rw [C.advance 0x42010008 s4 rfl rfl (by decide) (by exact C.ret_zero s3 2 rfl) (by decide)]
  rfl

end Cert_checks_rv32imc

#print axioms Cert_checks_rv32imc.correspondence
#print axioms Cert_checks_rv32imc.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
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

namespace Cert_checks_rv32imc
def source (x y z : WordR) : Nat := ((((((x.val * 3) + 10) - 2) / 1) + ((((x.val * 3) + 10) - 2) % 1)) + (0 - 0))
theorem inhabited : ∃ x y z : WordR, (x.val < 1000) := by
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (x.val < 1000)) :
    C.Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [rOr, Nat.or_comm] <;> rfl)
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (x.val < 1000)) :
    ∃ v, C.Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v = (x.val * 3 + 8))) := by
  refine ⟨source x y z, application x y z s h0, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_checks_rv32imc
