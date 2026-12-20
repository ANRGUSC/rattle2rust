import Model
open Embedded Straight
namespace SimpleCLI
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
-- Git blob dec3aaeb2185bd4e53aa34927844f4f6ee194617
def app : Program := {
  setup := [.beginPort 115200,.threadStart false,.beginCLI,.welcome,.console], loop := [],
  port := { name := "SimpleCLI", slots := 2, trace := #[], body :=
    (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
    (.seq (.effect (.device (.val 1) (.val 115200) (.val 0)))
    (.seq (.effect (.device (.val 847) (.val 0) (.val 0)))
    (.seq (.effect (.device (.val 848) (.val 0) (.val 0)))
    (.seq (.effect (.device (.val 837) (.val 5) (.val 0)))
    (.seq (.effect (.device (.val 852) (.val 0) (.val 0))) .skip))))) .skip) .skip) } }
theorem spelling : cpp "setup" app.setup ++ cpp "loop" app.loop =
  "void setup() {\n  Serial.begin(115200);\n  OThread.begin(false);\n  OThreadCLI.begin();\n  Serial.println(\"OpenThread CLI started - type 'help' for a list of commands.\");\n  OThreadCLI.startConsole(Serial);\n}\nvoid loop() {}\n" := by decide
theorem setupIR : denotation app.setup = [(1,.const 115200),(847,.const 0),(848,.const 0),(837,.const 5),(852,.const 0)] := by decide
theorem loopIR : denotation app.loop = [] := by decide

theorem step : Equivalent app := by
  rintro ⟨b,r⟩ m
  have ok (i : Nat) : (r i).val < 4294967296 := (r i).isLt
  rw [same]
  cases b <;>
    simp (config := {maxDischargeDepth := 1}) [event,reset,setupIR,loopIR,trace,arg,List.zipIdx,
      app,denotation,ops,advance,dispatch,
      show (Flow.next == Flow.stop) = false from rfl,discard,Functor.mapConst,Functor.map,
      StateT.map,Except.map,execute,eval,applyOp,assign,store,getThe,MonadStateOf.get,
      MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,StateT.get,StateT.set,
      Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,checked,modulus,ok]
    <;> rfl

theorem allHistories (xs : List Input) (m : Array Nat) :
    run app xs m = .ok (expected xs m) := histories app step xs m
#print axioms allHistories
end SimpleCLI
