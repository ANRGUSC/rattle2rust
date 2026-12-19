import Button
import Compile
import Preemption
open C3
namespace Embedded
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def image (w : Words) : Array Nat :=
  #[w.a.toNat,w.b.toNat,w.x.toNat,w.y.toNat] ++ Array.replicate 124 0

def regs : Input → Array Nat
 | .edge b => #[2,if b then 1 else 0,0]
 | .poll => #[1,0,0]

def uart (rs : Reports) : Array Row :=
  (rs.map fun (pin,count) => #[605,pin,count.toNat,0]).toArray

def tick (mem : Array Nat) (i : Input) (rs : Reports) : Except String (Array Nat) := do
  let (f,t) ← execute 32 button {mem,reg := regs i,trace := uart rs}
  if f != .next || t.pos != (uart rs).size then throw "bad report"
  return t.mem

theorem event (s : Source) (i : Input) :
    tick (image (encode s)) i (sketch s i).2 =
      .ok (image (encode (sketch s i).1)) := by
  rcases s with ⟨⟨a,x⟩,⟨b,y⟩⟩
  cases i with
  | edge v =>
    cases v <;>
     simp [show (Flow.next != Flow.next) = false from rfl,discard,Functor.mapConst,Functor.map,StateT.map,Except.map,tick,button,regs,image,encode,sketch,hit,uart,execute,eval,assign,store,applyOp,
       getThe,MonadStateOf.get,MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,
       StateT.get,StateT.set,Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,checked,modulus,UInt32.toNat_add]
  | poll => cases x <;> cases y <;>
     simp [show (Flow.next != Flow.next) = false from rfl,discard,Functor.mapConst,Functor.map,StateT.map,Except.map,tick,button,regs,image,encode,sketch,report,uart,execute,eval,assign,store,applyOp,
       getThe,MonadStateOf.get,MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,
       StateT.get,StateT.set,Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,checked,modulus]

-- Check every ordered report against the executable tree. A missing,
-- additional, or incorrect call aborts the run rather than advancing it.
def play (s : Source) (mem : Array Nat) : List Input → Except String (Array Nat × Reports)
 | [] => .ok (mem,[])
 | i::xs => do
    let (t,rs) := sketch s i
    let next ← tick mem i rs
    let (final,rest) ← play t next xs
    return (final,rs ++ rest)

theorem allEvents (s : Source) (xs : List Input) :
    play s (image (encode s)) xs =
    .ok (image (encode (run sketch s xs).1),(run sketch s xs).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [play,run,event,ih,Bind.bind,Except.bind]
    rfl

theorem fromInterrupts (xs : List Micro) :
    play {} (image (encode {})) (history empty (schedule start xs)) =
      .ok (image (finish (run micro start xs).1).words,(run micro start xs).2) := by
  rw [allEvents,preemptReports]
  have h := congrArg Prod.fst (preempt start xs)
  change finish (run micro start xs).1 = (run hw initial (schedule start xs)).1 at h
  have p := (fromBoot (schedule start xs)).1.2
  have q := serialized empty (schedule start xs)
  change run sketch {} (history empty (schedule start xs)) = _ at q
  rw [h,p,q]

def boot : Except String (Array Nat) := do
  let calls : Array Row := #[#[1,115200,0,0],#[36,16,2,0],#[36,17,2,0],
    #[600,16,2,0],#[600,17,2,0]]
  let (f,t) ← compiled 32 button {reg := #[0,0,0], trace := calls}
  if f != .next || t.pos != 5 then throw "bad setup"
  return t.mem

theorem initialized : boot = .ok (image (encode {})) := by
  rw [boot,same]
  simp [show (Flow.next != Flow.next) = false from rfl,discard,Functor.mapConst,Functor.map,
    StateT.map,Except.map,button,image,encode,execute,eval,applyOp,
    getThe,MonadStateOf.get,MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,
    StateT.get,StateT.set,Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,checked,modulus]
  rfl

theorem bootAndRun (xs : List Micro) :
    (boot >>= fun mem => play {} mem (history empty (schedule start xs))) =
      .ok (image (finish (run micro start xs).1).words,(run micro start xs).2) := by
  rw [initialized]
  exact fromInterrupts xs

#print axioms bootAndRun
end Embedded
