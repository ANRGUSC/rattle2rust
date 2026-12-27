import Arm64.Machine
import JointClamp
open Arm64.Machine
namespace ArmClamp

open Lean in
elab "arm_text" : term => do
  let image ← IO.FS.readBinFile "arm.elf"
  let bytes := (image.extract 0x10000 0x1000c).data.toList
  Meta.mkListLit (mkConst ``Nat) (bytes.map (fun b => mkNatLit b.toNat))

def code : List Byte := (arm_text : List Nat).map (BitVec.ofNat 8)
def cfg : Config := ⟨[⟨0x10000, 12, .rom⟩], fun a => code[a.toNat - 0x10000]?.getD 0⟩

theorem cmpAt : instrAt cfg 65536 = some (.alu .sub true false 32 0 (.sh 1 .lsl 0)) := by decide +kernel
theorem selectAt : instrAt cfg 65540 = some (.csel .id false 0 0 1 .cc) := by decide +kernel
theorem retAt : instrAt cfg 65544 = some (.ret 30) := by decide +kernel

def arg (s : State) (n : Reg) := (lo (s.r n)).toNat

theorem contract (s : State) (pc : s.pc = 65536)
    (h0 : (65536 : Word) ≠ s.r 30) (h1 : 65540#64 ≠ s.r 30)
    (h2 : 65544#64 ≠ s.r 30)
    (_pre : CompilerElaborated.pre (arg s 0) (arg s 1)) :
    ∃ t, run cfg (s.r 30) 3 s = .done t ∧ t.pc = s.r 30 ∧
      CompilerElaborated.post (arg t 0) (arg s 0) (arg s 1) := by
  rw [run, ite_eq_right (pc ▸ h0), step_at cmpAt pc]
  simp [exec, State.adv, State.get, State.set, pc, Alu.flags, Opnd.val, Sh.val, lo, up]
  rw [run]
  simp only [h1, ↓reduceIte]
  rw [step_at selectAt (by rfl)]
  simp [exec, State.put, State.adv, State.get, State.set, cmp_cc, Sel.val]
  rw [run]
  simp only [h2, ↓reduceIte]
  rw [step_at retAt (by rfl)]
  simp [exec, State.get, run, CompilerElaborated.post_characterizes, arg, lo]
  simp [BitVec.lt_def, apply_ite BitVec.toNat, apply_ite (fun n : Nat => n % 4294967296)]
#print axioms contract
end ArmClamp

namespace Campaign7.Clamp.Joint
open ArmClamp Campaign6

/-- Both backends return the same result for the same two unsigned arguments. -/
theorem cross_backend (s : State) (r : RegFile) (pc : s.pc = 65536)
    (h0 : (65536 : Word) ≠ s.r 30) (h1 : 65540#64 ≠ s.r 30)
    (h2 : 65544#64 ≠ s.r 30)
    (x : arg s 0 = (r 10).toNat) (limit : arg s 1 = (r 11).toNat)
    (pre : CompilerElaborated.pre (r 10).toNat (r 11).toNat) :
    (CompilerElaborated.sourceDigest = Mir.FixtureClamp.sourceDigest ∧
     CompilerElaborated.bodiesDigest = Mir.FixtureClamp.bodiesDigest ∧
     CompilerElaborated.functionId = Mir.FixtureClamp.functionId ∧
     CompilerElaborated.functionName = "rattle_preview::clamp") ∧
    ∃ v t, runElf image 32 r = some v ∧
      run cfg (s.r 30) 3 s = .done t ∧ t.pc = s.r 30 ∧
      arg t 0 = v.toNat ∧
      CompilerElaborated.post v.toNat (r 10).toNat (r 11).toNat ∧
      CompilerElaborated.post (arg t 0) (arg s 0) (arg s 1) := by
  obtain ⟨binding, v, rv, rp⟩ := source_bound_end_to_end r pre
  obtain ⟨t, arm, ret, ap⟩ := ArmClamp.contract s pc h0 h1 h2 (by rwa [x, limit])
  refine ⟨binding, v, t, rv, arm, ret, ?_, rp, ap⟩
  rw [CompilerElaborated.post_characterizes, x, limit] at ap
  exact ap.trans ((CompilerElaborated.post_characterizes _ _ _).mp rp).symm

#print axioms cross_backend
end Campaign7.Clamp.Joint
