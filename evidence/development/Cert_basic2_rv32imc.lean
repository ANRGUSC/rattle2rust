-- RV32IMC. ELF SHA-256 0544c980b846a652da9ae25cdeb0509ccfb2df0e22f366761a1e8308a2e4f2dd  file offset 4096
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace Cert_basic2_rv32imc
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : C.Image where
  base := 0x42010000
  entry := 0x42010000
  text := [
    .full (0x63, 0xe3, 0xa5, 0x00),
    .half 0x2e 0x85,
    .half 0x82 0x80 ]

def blocks : C.Plan := [
    /- 42010000 bltu 11, 10, 6 -/ (4, fun s => C.choose s 4 6 ((read s 11) < (read s 10))),
    /- 42010004 add 10, 0, 11 -/ (2, fun s => C.data 2 s (setReg s 10 ((read s 0) + (read s 11)))),
    /- 42010006 jalr 0, 1, 0 -/ (2, fun s => C.jumpTo s 2 0 (addr s 1 0 &&& 0xfffffffe)) ]

theorem checked : C.Valid image blocks := by
  apply C.validate [(4, .bltu 11 10 6), (2, .add 10 0 11), (2, .jalr 0 1 0)]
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
  if (mask y) < (mask x) then
    (mask x)
  else
    let a0 := mask (0 + (mask y))
    a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    C.Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    if (mask y) < (mask x) then
      (mask x)
    else
      let a0 := mask (mask (0 + (mask y)))
      a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  refine ⟨3, ?_⟩
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  by_cases h0 : (mask y) < (mask x)
  · rw [ite_eq_left h0]
    let s1 : State := {s0 with pc := 0x42010006}
    rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by change some (if (mask y) < (mask x) then branch s0 6 else C.fall 4 s0) = _; rw [ite_eq_left h0, C.taken s0 1107361792 6 1107361798 rfl rfl]) (by decide)]
    let s2 : State := {s1 with pc := 0}
    rw [C.advance 0x42010006 s2 rfl rfl (by decide) (by exact C.ret_zero s1 2 rfl) (by decide)]
    rfl
  · rw [ite_eq_right h0]
    let s1 : State := C.fall 4 s0
    rw [C.advance 0x42010000 s1 rfl rfl (by decide) (by change some (if (mask y) < (mask x) then branch s0 6 else C.fall 4 s0) = _; rw [ite_eq_right h0]) (by decide)]
    let s2 : State := C.fall 2 (write s1 10 (0 + (mask y)))
    rw [C.advance 0x42010004 s2 rfl rfl (by decide) (by rfl) (by decide)]
    let s3 : State := {s2 with pc := 0}
    rw [C.advance 0x42010006 s3 rfl rfl (by decide) (by exact C.ret_zero s2 2 rfl) (by decide)]
    rfl

end Cert_basic2_rv32imc

#print axioms Cert_basic2_rv32imc.correspondence
#print axioms Cert_basic2_rv32imc.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_basic2_rv32imc
def source (x y z : WordR) : Nat := (if (x.val < y.val) then y.val else x.val)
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
end Cert_basic2_rv32imc
