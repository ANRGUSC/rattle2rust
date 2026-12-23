import LinkedClamp
import HeaderContracts

/-! The final theorem uses the compiler-elaborated contract module, freshly
emitted by the pinned AnTT2Lean extraction/replay. No manually chosen
predicate replaces CompilerElaborated.pre/post. -/

namespace Campaign7.Clamp.Joint
open Campaign6
open Campaign6.Integration

/-- Both independently generated layers describe the very same source snapshot,
upstream bodies bytes and selected compiler item. These equalities are
kernel-reduced constants in the generated modules; the CLI reports the hashes. -/
theorem same_artifacts :
    CompilerElaborated.sourceDigest = Mir.FixtureClamp.sourceDigest ∧
    CompilerElaborated.bodiesDigest = Mir.FixtureClamp.bodiesDigest ∧
    CompilerElaborated.functionId = Mir.FixtureClamp.functionId ∧
    CompilerElaborated.functionName = "rattle_preview::clamp" := by decide +kernel

def exported : Contract := {
  pre := fun r => CompilerElaborated.pre (r 10).toNat (r 11).toNat
  post := fun r v => CompilerElaborated.post v.toNat (r 10).toNat (r 11).toNat
}

def modeled : Contract := { pre := Clamp.pre, post := Clamp.post }

/-- Scalar semantics correspondence for every pre-state and returned value,
not just the values chosen by the machine implementation. -/
theorem corresponds : Corresponds exported modeled := by
  constructor
  · intro r
    exact CompilerElaborated.pre_iff (r 10).toNat (r 11).toNat
  · intro r v
    exact CompilerElaborated.post_iff v.toNat (r 10).toNat (r 11).toNat

/-- Independent proof of the mathematical contract using actual decoded MIR.
This result is independent of the RV32 implementation/certificate. -/
theorem mir_satisfies (r : RegFile) (v : W) (_h : modeled.pre r)
    (h : Mir.FixtureClamp.body.run (env layout r) = some v) :
    modeled.post r v := by
  rw [input_env, Mir.FixtureClamp.exact] at h
  have hv := Option.some.inj h
  rw [← hv]
  exact value_post r

/-- End-to-end for the exact linked ELF bytes: if the actual exported AnTT
precondition holds, the machine returns in the modeled bound, and its value
satisfies the actual exported AnTT postcondition. Uses the general
composition theorem with a MIR proof and an independent expression bridge. -/
theorem end_to_end (r : RegFile)
    (h : CompilerElaborated.pre (r 10).toNat (r 11).toNat) :
    ∃ v, runElf image 32 r = some v ∧
      CompilerElaborated.post v.toNat (r 10).toNat (r 11).toNat :=
  mir_contract_to_elf layout Mir.FixtureClamp.body sourceExpr certExpr image 32
    exported modeled source_shape cert_shape expression_equal corresponds
    mir_satisfies r h

/-- Final bundled claim explicitly includes exact source/MIR/item identity. -/
theorem source_bound_end_to_end (r : RegFile)
    (h : CompilerElaborated.pre (r 10).toNat (r 11).toNat) :
    (CompilerElaborated.sourceDigest = Mir.FixtureClamp.sourceDigest ∧
    CompilerElaborated.bodiesDigest = Mir.FixtureClamp.bodiesDigest ∧
    CompilerElaborated.functionId = Mir.FixtureClamp.functionId ∧
    CompilerElaborated.functionName = "rattle_preview::clamp") ∧
    ∃ v, runElf image 32 r = some v ∧
      CompilerElaborated.post v.toNat (r 10).toNat (r 11).toNat :=
  ⟨same_artifacts, end_to_end r h⟩

theorem every_return (r : RegFile)
    (h : CompilerElaborated.pre (r 10).toNat (r 11).toNat)
    (v : W) (returned : runElf image 32 r = some v) :
    CompilerElaborated.post v.toNat (r 10).toNat (r 11).toNat := by
  obtain ⟨u, hu, hp⟩ := end_to_end r h
  rw [returned] at hu
  have huv := Option.some.inj hu
  rw [huv]
  exact hp

/-- The exact compiler-exported relation characterizes the intended setpoint
function uniquely, not merely a safety bound. -/
theorem exact_exported_result (r : RegFile)
    (h : CompilerElaborated.pre (r 10).toNat (r 11).toNat) :
    ∃ v, runElf image 32 r = some v ∧
      v.toNat = (if (r 10).toNat < (r 11).toNat then (r 10).toNat else (r 11).toNat) := by
  obtain ⟨v, hv, hp⟩ := end_to_end r h
  exact ⟨v, hv, (CompilerElaborated.post_characterizes _ _ _).mp hp⟩

#print axioms same_artifacts
#print axioms corresponds
#print axioms mir_satisfies
#print axioms end_to_end
#print axioms source_bound_end_to_end
#print axioms every_return
#print axioms exact_exported_result

end Campaign7.Clamp.Joint
