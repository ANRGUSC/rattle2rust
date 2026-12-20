import Model
open Embedded Straight
namespace SimpleNode
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
-- Git blob d17b692cc740cb85b9e88180fac653d4e3cc3255
def app : Program := {
  setup := [.beginPort 115200,.threadStart true,.beginCLI,.networkInfo], loop := [.roleBanner,.roleValue,.delay 5000],
  port := { name := "SimpleNode", slots := 2, trace := #[], body :=
    (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
    (.seq (.effect (.device (.val 1) (.val 115200) (.val 0)))
    (.seq (.effect (.device (.val 847) (.val 1) (.val 0)))
    (.seq (.effect (.device (.val 848) (.val 0) (.val 0)))
    (.seq (.effect (.device (.val 849) (.val 0) (.val 0))) .skip)))) (.cond (.bin "==" (.localVar 0) (.val 1))
    (.seq (.effect (.device (.val 837) (.val 4) (.val 0)))
    (.seq (.effect (.device (.val 851) (.device (.val 850) (.val 0) (.val 0)) (.val 0)))
    (.seq (.effect (.device (.val 2) (.val 5000) (.val 0))) .skip))) .skip)) .skip) } }
theorem spelling : cpp "setup" app.setup ++ cpp "loop" app.loop =
  "void setup() {\n  Serial.begin(115200);\n  OThread.begin();\n  OThreadCLI.begin();\n  OThread.otPrintNetworkInformation(Serial);\n}\nvoid loop() {\n  Serial.print(\"Thread Node State: \");\n  Serial.println(OThread.otGetStringDeviceRole());\n  delay(5000);\n}\n" := by decide
theorem setupIR : denotation app.setup = [(1,.const 115200),(847,.const 1),(848,.const 0),(849,.const 0)] := by decide
theorem loopIR : denotation app.loop = [(837,.const 4),(850,.const 0),(851,.result 1),(2,.const 5000)] := by decide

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
end SimpleNode
