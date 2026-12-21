import Loop
import LoopData

namespace Weighted.Loop
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- The certificate only reads aligned words in this table. All other
-- addresses return zero in this particular total memory instance.
def memory (p : Word) : Word :=
  let delta := (p - sampleStart).toNat
  if delta % 4 ≠ 0 then 0 else
    linkedWords[delta / 4]?.getD 0


theorem buffer_layout : layout memory ticksStart ticksLimit fixture := by
  simp [fixture, layout, sample, memory, linkedWords, sampleStart, ticksStart, ticksLimit, bufferAddress]

theorem exact_uart :
    (BitVec.ofNat 32 (0xfffffffa + (fixture.map contribution).sum),
      expected 0xfffffffa fixture) =
    (observedTotal, observed.map (fun w => (0x60000000, w))) := by
  rfl

theorem linked_execution (r : Registers) :
    firmware memory r = some (observedTotal, observed.map (fun w => (0x60000000, w))) := by
  rw [fixed_buffer memory fixture r (by decide) buffer_layout, exact_uart]

#print axioms buffer_layout
#print axioms exact_uart
#print axioms linked_execution
end Weighted.Loop

open Lean Weighted Weighted.Loop in
run_cmd do
  let env ← getEnv
  for (name, required) in [
      (``linked_execution, ``fixed_buffer),
      (``linked_execution, ``buffer_layout),
      (``linked_execution, ``exact_uart),
      (``fixed_buffer, ``setup),
      (``fixed_buffer, ``compiled),
      (``compiled, ``Weighted.Loop.head),
      (``compiled, ``one_reading),
      (``compiled, ``uart_line),
      (``compiled, ``uart_execution),
      (``compiled, ``Weighted.Loop.control),
      (``implements_stream, ``all_streams),
      (``implements_stream, ``compiled)] do
    let some decl := env.find? name | throwError "missing {name}"
    let some body := decl.value? true | throwError "missing body for {name}"
    unless body.getUsedConstants.contains required do
      throwError "missing reference {name} to {required}"
  logInfo "Checked compiled loop references"
