import Button
import Persistence
import Compile
namespace Embedded
open C3.Counter
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def restart (n : UInt32) : Except String Nat := do
  let m := (n+1).toNat
  let calls : Array Row := #[#[1,115200,0,0],#[7,0,0,0],#[19,0,0,0],#[20,0,0,n.toNat],
    #[3,7,m,0],#[21,m,0,0],#[22,0,0,0],#[9,4,0,0],#[2,10000,0,0],#[23,0,0,0]]
  let (f,t) ← compiled 32 counter {reg := #[0,0,0],trace := calls}
  if f != .next || t.pos != 10 then throw "bad reboot"
  return t.reg[2]!

theorem reboot (n : UInt32) : restart n = .ok (n+1).toNat := by
  have bound : n.toNat < 4294967296 := n.toNat_lt
  rw [restart,same]
  simp [show (Flow.next != Flow.next) = false from rfl,discard,Functor.mapConst,Functor.map,
    StateT.map,Except.map,counter,execute,eval,applyOp,assign,UInt32.toNat_add,bound,
    getThe,MonadStateOf.get,MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,
    StateT.get,StateT.set,Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,checked,modulus]

def resetLoop (s : Store) : Nat → Except String (Store × List UInt32)
  | 0 => .ok (s,[])
  | k+1 => do
    let v := UInt32.ofNat (← restart (s.getD 0))
    let (t,out) ← resetLoop (some v) k
    return (t,v::out)

theorem resets (s : Store) (n : Nat) :
    resetLoop s n = .ok (boots source s (List.replicate n .afterCommit)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [UInt32.ofNat_toNat,resetLoop,reboot,List.replicate_succ,boots,source,Bind.bind,Except.bind,ih]
    <;> rfl
#print axioms resets
end Embedded
