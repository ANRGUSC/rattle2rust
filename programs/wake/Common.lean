import Trees
import Compile
namespace Wake
open Embedded
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def reason (r : Nat) : Row :=
  if r < 2 then #[905,r,0,0] else if r ≤ 6 then #[902,r,0,0] else #[905,r,0,0]

def common (n r : Nat) : Array Row :=
  #[#[1,115200,0,0],#[2,1000,0,0],#[900,n+1,0,0],#[901,0,0,r],reason r]

def timer : Array Row := #[#[907,5000000,0,0],#[908,5,0,0],#[902,7,0,0],#[915,0,0,0],#[912,0,0,0]]
def external : Array Row := #[#[909,33,1,0],#[910,33,0,0],#[911,33,0,0],#[902,7,0,0],#[912,0,0,0]]
def touch (pin : Nat) : Array Row := #[#[903,0,0,pin],if pin < 15 then #[904,pin,0,0] else #[902,8,0,0],
  #[906,3,500,0],#[902,7,0,0],#[912,0,0,0]]

def boot (body : Cmd) (n : Nat) (calls : Array Row) : Except String Nat := do
  let (f,t) ← compiled 32 body {reg := #[0,n,0,0],trace := calls}
  if f != .next || t.pos != 10 then throw "bad wakeup"
  return t.mem[0]!

@[simp] theorem firstWord (x : Nat) : ((Array.replicate 128 0).setIfInBounds 0 x)[0]! = x := by rfl

end Wake
