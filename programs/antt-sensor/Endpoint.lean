import Application
import StepProof

namespace Weighted.Loop.Application
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

/-- One parsed program, one ELF and two views of the same execution. The
instruction-level derivation uses the concrete initial state in Steps.Exec.
The parametric loop and entry results remain available through correct. -/
theorem certified :
    ∃ a, parseApp source = some a ∧ correct a firmwareBytes ∧
      Steps.Exec firmwareBytes 815 (a.result initial fixture)
        (a.trace initial fixture ++ endWrites) (pcAt 0x160) := by
  obtain ⟨a, parsedApp, ok⟩ := source_to_firmware
  refine ⟨a, parsedApp, ok, ?_⟩
  have agree := ok.2.2.2.1 initial fixture
  have total := congrArg Prod.fst agree
  have lines := congrArg Prod.snd agree
  change a.result initial fixture = _ at total
  change a.trace initial fixture = _ at lines
  rw [total, lines]
  exact Steps.boot

#print axioms certified
end Weighted.Loop.Application

open Lean Weighted.Loop Weighted.Loop.Application in
run_cmd do
  let env ← getEnv
  let some decl := env.find? ``certified | throwError "missing certificate"
  let some body := decl.value? true | throwError "missing proof"
  for dep in [``source_to_firmware, ``Steps.boot] do
    unless body.getUsedConstants.contains dep do
      throwError "missing proof dependency {dep}"
