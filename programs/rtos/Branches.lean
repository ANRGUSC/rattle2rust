import Tasks
namespace QueueBridge
open Embedded

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def boot : Event :=
  ⟨0,0,#[#[1,115200,0,0],#[860,10,65,1],#[861,2048,2,0],#[861,2048,1,0],#[862,63,0,0]]⟩

theorem bootOk (m : Array Nat) : advance (compiled 96) port boot m = .ok blank := by
  rw [same]
  unfold boot blank
  reducePort
  try rfl

theorem background (m : Array Nat) :
    advance (compiled 96) port ⟨1,0,#[#[2,1000,0,0]]⟩ m = .ok m := by
  rw [same]
  reducePort
  try rfl

-- Responses of the abstract receive service. A still-blocked FreeRTOS call
-- is not a completed event and needs neither of these replies.
theorem emptyReply (m : Array Nat) :
    advance (compiled 96) port ⟨3,0,#[#[866,0,0,0]]⟩ m = .ok m := by
  rw [same]
  reducePort
  try rfl

theorem errorReply (m : Array Nat) :
    advance (compiled 96) port ⟨3,0,#[#[866,0,0,255],#[870,2,0,0]]⟩ m = .ok m := by
  rw [same]
  reducePort
  try rfl

def delayLoop : Cmd := .cycle (.val 1)
  (.seq (.effect (.device (.val 2) (.val 1000) (.val 0))) .skip)

theorem delayStep (k p : Nat) (s : Machine) (row : s.trace[p]? = some #[2,1000,0,0]) :
    execute (k+3) delayLoop {s with pos := p} =
      execute (k+2) delayLoop {s with pos := p+1} := by
  unfold delayLoop
  rw [execute]
  generalize execute (k+2) (.cycle _ _) = loopFn
  reduceTask
  try rfl

theorem delayPrefix (k : Nat) (pre : List Row) (s : Machine) :
    execute (k+2) delayLoop
      {s with trace := (pre ++ List.replicate k #[2,1000,0,0]).toArray, pos := pre.length} =
      .error "fuel" := by
  induction k generalizing pre with
  | zero => rfl
  | succ k ih =>
    let r : Row := #[2,1000,0,0]
    rw [List.replicate_succ]
    refine Eq.trans (delayStep k pre.length
        {s with trace := (pre ++ r :: List.replicate k r).toArray}
        (traceHead pre _ r)) ?_
    simpa [r,List.append_assoc] using ih (pre ++ [r])

def bootFailure (k : Nat) : Event :=
  ⟨0,0, (#[1,115200,0,0] :: #[860,10,65,0] :: #[870,0,0,0] ::
    List.replicate k #[2,1000,0,0]).toArray⟩

theorem setupFailure (k : Nat) (m : Array Nat) :
    advance (compiled (k+9)) port (bootFailure k) m = .error "fuel" := by
  have h := delayPrefix k [#[1,115200,0,0],#[860,10,65,0],#[870,0,0,0]]
    {reg := #[0,0] ++ Array.replicate 6 0}
  unfold delayLoop at h
  simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at h
  rw [same]
  unfold bootFailure
  reducePort
  try rfl

#print axioms bootOk
#print axioms background
#print axioms emptyReply
#print axioms errorReply
#print axioms setupFailure
end QueueBridge
