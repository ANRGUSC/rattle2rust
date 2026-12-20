import Model
open Embedded Straight
namespace TouchRead
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
-- Git blob 8e93ba44691005797cce215d214fd90f65bbfe7e
def app : Program := {
  setup := [.beginPort 115200,.delay 1000,.touchBanner], loop := [.touchValue,.delay 1000],
  port := { name := "TouchRead", slots := 2, trace := #[], body :=
    (.seq (.cond (.bin "==" (.localVar 0) (.val 0))
    (.seq (.effect (.device (.val 1) (.val 115200) (.val 0)))
    (.seq (.effect (.device (.val 2) (.val 1000) (.val 0)))
    (.seq (.effect (.device (.val 810) (.val 0) (.val 0))) .skip))) (.cond (.bin "==" (.localVar 0) (.val 1))
    (.seq (.effect (.device (.val 811) (.device (.val 812) (.val 1) (.val 0)) (.val 0)))
    (.seq (.effect (.device (.val 2) (.val 1000) (.val 0))) .skip)) .skip)) .skip) } }
theorem spelling : cpp "setup" app.setup ++ cpp "loop" app.loop =
  "void setup() {\n  Serial.begin(115200);\n  delay(1000);\n  Serial.println(\"ESP32 Touch Test\");\n}\nvoid loop() {\n  Serial.println(touchRead(T1));\n  delay(1000);\n}\n" := by decide
theorem setupIR : denotation app.setup = [(1,.const 115200),(2,.const 1000),(810,.const 0)] := by decide
theorem loopIR : denotation app.loop = [(812,.const 1),(811,.result 0),(2,.const 1000)] := by decide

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
end TouchRead
