import Source
import Pipeline
import Segments
open Embedded Pipeline

namespace QueueBridge
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem lowByte (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

theorem cppWidth (n : Nat) : payload n = width 0 n := by simp [payload,width,Nat.min_comm]

theorem cppIdle (n : Nat) : idle n = true ↔ width 0 n = 0 := by
  simp [idle,width,lowByte] <;> omega

def waitEvent (n : Nat) : Event :=
  ⟨2, 0, #[#[822,0,0,n],#[2,delayMs,0,0]]⟩

theorem idleStep (n : Nat) (bound : n < 2147483648)
    (stop : idle n = true) (m : Array Nat) :
    advance (compiled 32) port (waitEvent n) m = .ok m := by
  have lo : n < 4294967296 := by omega
  have h : n &&& 255 = 0 := by simpa [idle] using stop
  rw [same]
  simp (config := {maxDischargeDepth := 1}) [advance,dispatch,port,waitEvent,delayMs,
    show (Flow.next == Flow.stop) = false from rfl,discard,Functor.mapConst,Functor.map,
    StateT.map,Except.map,execute,eval,applyOp,assign,store,getThe,MonadStateOf.get,
    MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,StateT.get,StateT.set,
    Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,checked,modulus,lo,h]
  <;> rfl

def polls (n : Nat) : Nat → Array Nat → Except String (Array Nat)
  | 0, m => .ok m
  | k+1, m => do polls n k (← advance (compiled 32) port (waitEvent n) m)

theorem noRead (n : Nat) (bound : n < 2147483648) (multiple : n % 256 = 0)
    (k : Nat) (m : Array Nat) : polls n k m = .ok m := by
  have h : idle n = true := by simp [idle, lowByte,multiple]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [polls,idleStep n bound h m]
    exact ih

#print axioms cppWidth
#print axioms cppIdle
#print axioms noRead
end QueueBridge
