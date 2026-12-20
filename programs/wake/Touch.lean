import Common
open Embedded
namespace Wake
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000
theorem touchStep (n r pin : Nat) (hp : pin < 4294967296) (hn : n < 2147483647) (hr : r < 4294967296) :
    boot TouchWakeUp n (common n r ++ touch pin) = .ok (n+1) := by
  have n1 : n + 1 < 4294967296 := by omega
  rw [boot,same]
  have hn0 : n < 4294967296 := by omega
  by_cases lt : pin < 15 <;> by_cases lo : r < 2 <;> by_cases hi : r ≤ 6 <;>
    simp (config := {maxDischargeDepth := 1}) [show (Flow.next != Flow.next) = false from rfl,discard,Functor.mapConst,Functor.map,
    StateT.map,Except.map,TouchWakeUp,common,reason,touch,hp,lt,lo,hi,hr,n1,hn0,firstWord,
    execute,eval,applyOp,assign,store,getThe,MonadStateOf.get,MonadStateOf.set,call,get,set,
    MonadState.get,MonadState.set,StateT.get,StateT.set,Bind.bind,StateT.bind,Pure.pure,
    StateT.pure,Except.bind,Except.pure,checked,modulus] <;> first | rfl | omega

#print axioms touchStep
end Wake
