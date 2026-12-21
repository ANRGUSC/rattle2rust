import Lean.Elab.Command
import Lean.Util.FoldConsts
import Closed

namespace ShapeEdges
open RattleCaller CPU
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

private theorem rows :
    inputs.all (fun c => decide (c.initial.m (c.initial.r 12 + 132) < 2097152)) = true := by
  rfl

/-- For the observed entries the concrete traversal agrees with the
    abstract guard. The summaries need only the computed return values.
    Its final memory argument may even be set to the original memory. -/
theorem closed_guards :
    (inputs.map executeCalls).map (Option.map (fun p => p.2.2)) =
      (inputs.zip results).map (fun (c, n, yes) =>
        guarded c.initial.r (fun _ => n) (fun _ => yes) c.initial.m c.initial.m) := by
  rw [closed_calls.2, List.map_map]
  apply List.map_congr_left
  rintro ⟨c, n, yes⟩ h
  have valid : c.initial.m (c.initial.r 12 + 132) < 2097152 :=
    of_decide_eq_true (List.all_eq_true.mp rows c (List.of_mem_zip h).1)
  dsimp only [Function.comp_apply, guarded]
  rw [guarded_execution, ite_eq_left valid]
  rfl

#print axioms closed_guards
end ShapeEdges

open Lean ShapeEdges in
run_cmd do
  let env ← getEnv
  let some decl := env.find? ``closed_guards | throwError "missing closed_guards"
  let some body := decl.value? true | throwError "missing closed_guards body"
  for name in [``closed_calls, ``guarded_execution] do
    unless body.getUsedConstants.contains name do
      throwError "closed_guards lacks reference to {name}"
  logInfo "Checked guard agreement references"
