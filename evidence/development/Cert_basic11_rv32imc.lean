-- RV32IMC. ELF SHA-256 7d9d009c80e032c03f4d31c94d7180fe7c11ec2246e127caa74e8e2c320f46c8  file offset 4096
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace Cert_basic11_rv32imc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .full (0x33, 0x85, 0xa5, 0x02),
    .full (0x33, 0x05, 0xc5, 0x02),
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 mul 10, 11, 10 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 11) * (read s 10)))),
    /- 42010004 mul 10, 10, 12 -/ (4, fun s => C.data 4 s (setReg s 10 ((read s 10) * (read s 12)))),
    /- 42010008 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(4, .mul 10 11 10), (4, .mul 10 10 12), (2, .jalr 0 1 0)]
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
  let a0 := mask ((mask y) * (mask x))
  let a0 := mask (a0 * (mask z))
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask ((mask y) * (mask x)))
    let a0 := mask (mask (a0 * (mask z)))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  refine ⟨3, ?_⟩
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := C.fall 4 (write s0 10 ((mask y) * (mask x)))
  rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by rfl) (by decide)]
  let s2 : State := C.fall 4 (write s1 10 ((mask (mask ((mask y) * (mask x)))) * (mask z)))
  rw [C.advance 0x42010004 s2 rfl rfl (by decide) (by rfl) (by decide)]
  let s3 : State := {s2 with pc := 0}
  rw [C.advance 0x42010008 s3 rfl rfl (by decide) (by exact C.ret_zero s2 2 rfl) (by decide)]
  rfl

end Cert_basic11_rv32imc

#print axioms Cert_basic11_rv32imc.correspondence
#print axioms Cert_basic11_rv32imc.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_basic11_rv32imc
def source (x y z : WordR) : Nat := (mask ((mask (x.val * y.val)) * z.val))
theorem application (x y z : WordR) (s : State)  :
    C.Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
end Cert_basic11_rv32imc
