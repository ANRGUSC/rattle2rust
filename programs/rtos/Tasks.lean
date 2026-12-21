import Payload
namespace QueueBridge
open Embedded QueueModel Pipeline

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

macro "reducePort" : tactic =>
  `(tactic| simp (config := {maxDischargeDepth := 1}) [*,advance,dispatch,port,
    show (Flow.next == Flow.stop) = false from rfl,discard,Functor.mapConst,Functor.map,
    StateT.map,Except.map,execute.eq_2,execute.eq_3,execute.eq_4,execute.eq_5,execute.eq_6,
    execute.eq_7,execute.eq_8,execute.eq_9,execute.eq_10,eval,applyOp,assign,store,
    getThe,MonadStateOf.get,MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,
    StateT.get,StateT.set,Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,
    Except.pure,checked,modulus,Array.set!])

def full (a : Nat) : Event := ⟨2,0,#[#[822,0,0,a],#[863,0,0,0]]⟩

theorem waitOk (a : Nat) (bound : a < 2147483648) (idle : a &&& 255 = 0) :
    advance (compiled 96) port (waitEvent a) blank = .ok blank := by
  have lo : a < 4294967296 := by omega
  rw [same]
  unfold waitEvent delayMs
  reducePort
  try rfl

theorem fullOk (a : Nat) (bound : a < 2147483648) (busy : a &&& 255 ≠ 0) :
    advance (compiled 96) port (full a) blank = .ok blank := by
  have lo : a < 4294967296 := by omega
  rw [same]
  unfold full
  reducePort
  try rfl

theorem consumeAux (n j v p : Nat) (tr : Array Row)
    (hn : n ≤ 63) (pos : n ≠ 0)
    (av : tr[0]? = some #[866,0,0,n]) (got : tr[1]? = some #[867,n,0,0])
    (done : tr.size = p)
    (h : execute 84 outputLoop (receiver n 0 0 blank tr 2) =
        .ok (.next,receiver n j v blank tr p)) :
    advance (compiled 96) port ⟨3,0,tr⟩ blank = .ok blank := by
  have lo : n < 4294967296 := by omega
  have ne : n ≠ 255 := by omega
  have reg : #[3,0] ++ ((Array.replicate 6 0).setIfInBounds 3 n).setIfInBounds 4 0 =
      #[3,0,0,0,0,n,0,0] := rfl
  unfold outputLoop receiver at h
  rw [same]
  reducePort
  try rfl

theorem produceAux (a n slots p q l : Nat) (tr : Array Row) (m : Array Nat)
    (bound : a < 2147483648) (busy : a &&& 255 ≠ 0)
    (size : min (a &&& 255) 63 = n)
    (space : slots ≠ 0) (capacity : slots ≤ 10)
    (av : tr[0]? = some #[822,0,0,a]) (free : tr[1]? = some #[863,0,0,slots])
    (done : tr[q]? = some #[865,n,0,1]) (sz : tr.size = l) (qq : q+1 = l)
    (read : execute 85 readLoop (sender (a &&& 255) n 0 blank tr 2) =
        .ok (.next,sender (a &&& 255) n n m tr p))
    (send : execute 83 sendLoop (sender (a &&& 255) n 0 m tr p) =
        .ok (.next,sender (a &&& 255) n n blank tr q)) :
    advance (compiled 96) port ⟨2,0,tr⟩ blank = .ok blank := by
  have lo : a < 4294967296 := by omega
  have s : slots < 4294967296 := by omega
  have nn : n < 4294967296 := by omega
  have small : a &&& 255 < 4294967296 := by rw [lowByte]; omega
  have reg : #[2,0] ++ (((Array.replicate 6 0).setIfInBounds 0 (a &&& 255)).setIfInBounds
      1 n).setIfInBounds 2 0 = #[2,0,a &&& 255,n,0,0,0,0] := rfl
  have reset : #[2,0,a &&& 255,n,n,0,0,0].setIfInBounds 4 0 =
      #[2,0,a &&& 255,n,0,0,0,0] := rfl
  unfold readLoop sender at read
  unfold sendLoop sender at send
  rw [same]
  reducePort
  try rfl

def recvEvent (xs : Bytes) : Event :=
  ⟨3,0,(#[866,0,0,xs.length] :: #[867,xs.length,0,0] :: puts xs 0).toArray⟩

theorem recvOk (xs : Bytes) (ok : legal xs) (small : xs.length ≤ 63)
    (pos : xs.length ≠ 0) :
    advance (compiled 96) port (recvEvent xs) blank = .ok blank := by
  let head : List Row := [#[866,0,0,xs.length],#[867,xs.length,0,0]]
  obtain ⟨j,v,h⟩ := outputAll xs.length 0 0 84 blank head [] xs (by simp) small ok (by omega)
  unfold recvEvent
  refine consumeAux xs.length j v (2+(puts xs 0).length) _ small pos (by simp) (by simp)
    (by simp; omega) ?_
  simpa [head] using h

def sendEvent (a slots : Nat) (xs : Bytes) : Event :=
  ⟨2,0,(#[822,0,0,a] :: #[863,0,0,slots] ::
    (reads xs ++ copies xs 0 ++ [#[865,xs.length,0,1]])).toArray⟩

theorem sendOk (a slots : Nat) (xs : Bytes) (ok : legal xs)
    (bound : a < 2147483648) (busy : a &&& 255 ≠ 0)
    (size : min (a &&& 255) 63 = xs.length)
    (space : slots ≠ 0) (capacity : slots ≤ 10) :
    advance (compiled 96) port (sendEvent a slots xs) blank = .ok blank := by
  let head : List Row := [#[822,0,0,a],#[863,0,0,slots]]
  let ack : Row := #[865,xs.length,0,1]
  have small : xs.length ≤ 63 := by omega
  have h := readAll (a &&& 255) xs.length 0 85 blank head (copies xs 0 ++ [ack]) xs
    (by simp [blank]) (by simp) small ok (by omega)
  have g := sendAll (a &&& 255) xs.length 0 83 (head ++ reads xs) [ack] xs
    (by simp) small (by omega)
  unfold sendEvent
  refine produceAux a xs.length slots (2+xs.length) (2+xs.length+xs.length) (2+xs.length+xs.length+1) _
    (fill xs 0 blank) bound busy size space capacity (by simp) (by simp) ?_ ?_ rfl ?_ ?_
  · have z := traceHead (head ++ reads xs ++ copies xs 0) [] ack
    rw [show (head ++ reads xs ++ copies xs 0).length = 2+xs.length+xs.length by
      rw [List.length_append,List.length_append,readCount,copyCount]; rfl] at z
    simpa [head,ack,List.append_assoc] using z
  · simp; omega
  · simpa [head,ack,List.append_assoc] using h
  · simpa [head,ack,List.append_assoc,show 2+xs.length = xs.length+1+1 by omega] using g

#print axioms waitOk
#print axioms fullOk
#print axioms recvOk
#print axioms sendOk
end QueueBridge
