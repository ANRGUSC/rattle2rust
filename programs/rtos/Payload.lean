import Bridge

/-! Execute both data loops of the extracted Queue port for arbitrary byte payloads.
The rows are checked by Embedded.call. Empty command branches and each dispatch
are the actual ones in the extracted syntax tree, up to definitional equality. -/
namespace QueueBridge
open Embedded QueueModel Pipeline

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def readLoop : Cmd := .cycle (.bin "<" (.localVar 4) (.localVar 3))
  (.seq (.store (.localVar 4) (.bin "&" (.device (.val 823) (.val 0) (.val 0)) (.val 255)))
    (.seq (.assign 4 (.bin "+" (.localVar 4) (.val 1))) .skip))

def sendLoop : Cmd := .cycle (.bin "<" (.localVar 4) (.localVar 3))
  (.seq (.effect (.device (.val 864) (.localVar 4) (.load (.localVar 4))))
    (.seq (.store (.localVar 4) (.val 0))
      (.seq (.assign 4 (.bin "+" (.localVar 4) (.val 1))) .skip)))

def sender (a n i : Nat) (m : Array Nat) (tr : Array Row) (p : Nat) : Machine :=
  {mem := m, reg := #[2,0,a,n,i,0,0,0], trace := tr, pos := p}

macro "reduceTask" : tactic =>
  `(tactic| simp (config := {maxDischargeDepth := 1}) [*,
    show (Flow.next == Flow.stop) = false from rfl,discard,Functor.mapConst,Functor.map,
    StateT.map,Except.map,execute,eval,applyOp,assign,store,getThe,MonadStateOf.get,
    MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,StateT.get,StateT.set,
    Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,checked,modulus,
    Array.set!, Nat.and_two_pow_sub_one_eq_mod])

theorem readStep (a n i v k p : Nat) (m : Array Nat) (tr : Array Row)
    (lt : i < n) (nn : n ≤ 63) (h : v < 256) (space : i < m.size)
    (row : tr[p]? = some #[823,0,0,v]) :
    execute (k+6) readLoop (sender a n i m tr p) =
      execute (k+5) readLoop (sender a n (i+1) (m.set! i v) tr (p+1)) := by
  have byte : v &&& 255 = v := by rw [lowByte, Nat.mod_eq_of_lt h]
  have vi : v < 4294967296 := by omega
  have lt' : i+1 < 4294967296 := by omega
  have ni : ¬ m.size ≤ i := by omega
  unfold readLoop sender
  rw [execute]
  generalize execute (k+5) (.cycle _ _) = loopFn
  reduceTask
  try rfl


theorem sendStep (a n i v k p : Nat) (m : Array Nat) (tr : Array Row)
    (lt : i < n) (nn : n ≤ 63) (space : i < m.size)
    (mem : m[i]? = some v) (row : tr[p]? = some #[864,i,v,0]) :
    execute (k+7) sendLoop (sender a n i m tr p) =
      execute (k+6) sendLoop (sender a n (i+1) (m.set! i 0) tr (p+1)) := by
  have lt' : i+1 < 4294967296 := by omega
  have ni : ¬ m.size ≤ i := by omega
  have rv : m[i] = v := by simpa [space] using mem
  unfold sendLoop sender
  rw [execute]
  generalize execute (k+6) (.cycle _ _) = loopFn
  reduceTask
  try rfl

def fill : List Nat → Nat → Array Nat → Array Nat
  | [], _, m => m
  | v::vs, i, m => fill vs (i+1) (m.setIfInBounds i v)

def blank := Array.replicate 128 0

@[simp] theorem fillSize (xs i m) : (fill xs i m).size = m.size := by
  induction xs generalizing i m <;> simp_all [fill]

theorem fillFrame (xs i j m) (h : j < i) :
    (fill xs i m)[j]? = m[j]? := by
  induction xs generalizing i m with
  | nil => rfl
  | cons x xs ih =>
    rw [fill,ih _ _ (by omega), Array.getElem?_setIfInBounds_ne (by omega)]

theorem fillComm (xs i j m v) (h : j < i) :
    (fill xs i m).setIfInBounds j v = fill xs i (m.setIfInBounds j v) := by
  induction xs generalizing i m with
  | nil => rfl
  | cons x xs ih =>
    rw [fill,fill,ih _ _ (by omega),Array.setIfInBounds_comm _ _ (show i ≠ j by omega)]

theorem fillHead (v xs i) (h : i < 128) : (fill (v::xs) i blank)[i]? = some v := by
  rw [fill,fillFrame _ _ _ _ (by omega), Array.getElem?_setIfInBounds_self_of_lt]
  simpa [blank]

theorem clearHead (v xs i) : (fill (v::xs) i blank).set! i 0 = fill xs (i+1) blank := by
  rw [Array.set!_eq_setIfInBounds,fill,fillComm _ _ _ _ _ (by omega),
    Array.setIfInBounds_setIfInBounds]
  simp [blank]

def reads (xs : List Nat) : List Row := xs.map fun v => #[823,0,0,v]
def copies : List Nat → Nat → List Row
  | [], _ => []
  | v::vs, i => #[864,i,v,0] :: copies vs (i+1)

@[simp] theorem readCount (xs) : (reads xs).length = xs.length := by simp [reads]
@[simp] theorem copyCount (xs i) : (copies xs i).length = xs.length := by
  induction xs generalizing i <;> simp_all [copies]

theorem traceHead (pre post : List Row) (x : Row) :
    (pre ++ x :: post).toArray[pre.length]? = some x := by
  simp [List.getElem?_append_right]

theorem readDone (a n k m tr p) :
    execute (k+1) readLoop (sender a n n m tr p) = .ok (.next,sender a n n m tr p) := by
  unfold readLoop sender
  rw [execute]
  generalize execute k (.cycle _ _) = loopFn
  reduceTask

theorem sendDone (a n k m tr p) :
    execute (k+1) sendLoop (sender a n n m tr p) = .ok (.next,sender a n n m tr p) := by
  unfold sendLoop sender
  rw [execute]
  generalize execute k (.cycle _ _) = loopFn
  reduceTask

def legal (xs : List Nat) := ∀ v ∈ xs, v < 256

theorem readAll (a n i k : Nat) (m : Array Nat) (pre post : List Row) (xs : List Nat)
    (sz : 128 = m.size) (hn : i + xs.length = n) (nn : n ≤ 63) (ok : legal xs)
    (fuel : xs.length+6 ≤ k) :
    let tr := (pre ++ (reads xs ++ post)).toArray
    execute k readLoop (sender a n i m tr pre.length) =
      .ok (.next,sender a n n (fill xs i m) tr (pre.length+xs.length)) := by
  induction xs generalizing i m pre k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hn
    subst i
    cases k with
    | zero => omega
    | succ k => exact readDone _ _ _ _ _ _
  | cons x xs ih =>
    simp only [List.length_cons] at hn fuel
    let head : Row := #[823,0,0,x]
    obtain ⟨j,hj⟩ : ∃ j, k = j+6 := ⟨k-6,by omega⟩
    subst k
    dsimp only
    refine Eq.trans (readStep a n i x j _ m _ (by omega) nn (ok _ (by simp)) (by omega)
          (traceHead pre (reads xs ++ post) head)) ?_
    have next := ih (i+1) (j+5) (m.set! i x) (pre ++ [head]) (by simp [sz])
      (by omega) (fun y hy => ok y (by simp [hy])) (by omega)
    dsimp only at next
    simpa only [fill, reads, head, List.length_cons, List.length_append, List.length_singleton,List.length_nil,List.nil_append,Nat.zero_add,
      List.append_assoc, List.singleton_append,List.map_cons,List.cons_append,
      Nat.add_assoc, Nat.add_comm 1 _,Array.set!_eq_setIfInBounds] using next

theorem sendAll (a n i k : Nat) (pre post : List Row) (xs : List Nat)
    (hn : i + xs.length = n) (nn : n ≤ 63) (fuel : xs.length+7 ≤ k) :
    let tr := (pre ++ (copies xs i ++ post)).toArray
    execute k sendLoop (sender a n i (fill xs i blank) tr pre.length) =
      .ok (.next,sender a n n blank tr (pre.length+xs.length)) := by
  induction xs generalizing i pre k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hn
    subst i
    cases k with
    | zero => omega
    | succ k => exact sendDone _ _ _ _ _ _
  | cons x xs ih =>
    simp only [List.length_cons] at hn fuel
    let head : Row := #[864,i,x,0]
    obtain ⟨j,hj⟩ : ∃ j, k = j+7 := ⟨k-7,by omega⟩
    subst k
    dsimp only
    refine Eq.trans (sendStep a n i x j _ (fill (x::xs) i blank) _ (by omega) nn (by simp [blank]; omega)
          (fillHead _ _ _ (by omega)) (traceHead pre (copies xs (i+1) ++ post) head)) ?_
    rw [clearHead]
    have next := ih (i+1) (j+6) (pre ++ [head]) (by omega) (by omega)
    dsimp only at next
    simpa only [copies, head,List.length_cons,List.length_append,List.length_singleton,List.length_nil,List.nil_append,Nat.zero_add,
      List.append_assoc,List.singleton_append,List.cons_append,Nat.add_assoc,Nat.add_comm 1 _] using next

def outputLoop : Cmd := .cycle (.bin "<" (.localVar 6) (.localVar 5))
  (.seq (.assign 7 (.device (.val 868) (.localVar 6) (.val 0)))
    (.seq (.cond (.bin "==" (.localVar 7) (.val 0)) (.seq .stop .skip) .skip)
      (.seq (.effect (.device (.val 869) (.localVar 6) (.localVar 7)))
        (.seq (.assign 6 (.bin "+" (.localVar 6) (.val 1))) .skip))))

def receiver (n i v : Nat) (m : Array Nat) (tr : Array Row) (p : Nat) : Machine :=
  {mem := m, reg := #[3,0,0,0,0,n,i,v], trace := tr, pos := p}

def puts : List Nat → Nat → List Row
  | [], _ => []
  | 0::_, i => [#[868,i,0,0]]
  | v::vs, i => #[868,i,0,v] :: #[869,i,v,0] :: puts vs (i+1)

theorem outputDone (n v k m tr p) :
    execute (k+1) outputLoop (receiver n n v m tr p) = .ok (.next,receiver n n v m tr p) := by
  unfold outputLoop receiver
  rw [execute]
  generalize execute k (.cycle _ _) = loopFn
  reduceTask

theorem outputStop (n i old k p : Nat) (m : Array Nat) (tr : Array Row)
    (lt : i < n) (row : tr[p]? = some #[868,i,0,0]) :
    execute (k+8) outputLoop (receiver n i old m tr p) =
      .ok (.next, receiver n i 0 m tr (p+1)) := by
  unfold outputLoop receiver
  rw [execute]
  generalize execute (k+7) (.cycle _ _) = loopFn
  reduceTask
  try rfl

theorem outputStep (n i old v k p : Nat) (m : Array Nat) (tr : Array Row)
    (lt : i < n) (nn : n ≤ 63) (h : v < 256) (nz : v ≠ 0)
    (row : tr[p]? = some #[868,i,0,v]) (ack : tr[p+1]? = some #[869,i,v,0]) :
    execute (k+8) outputLoop (receiver n i old m tr p) =
      execute (k+7) outputLoop (receiver n (i+1) v m tr (p+2)) := by
  have vi : v < 4294967296 := by omega
  have lt' : i+1 < 4294967296 := by omega
  unfold outputLoop receiver
  rw [execute]
  generalize execute (k+7) (.cycle _ _) = loopFn
  reduceTask
  try rfl

theorem outputAll (n i old k : Nat) (m : Array Nat) (pre post : List Row) (xs : List Nat)
    (hn : i + xs.length = n) (nn : n ≤ 63) (ok : legal xs)
    (fuel : xs.length+8 ≤ k) :
    let tr := (pre ++ (puts xs i ++ post)).toArray
    ∃ j v, execute k outputLoop (receiver n i old m tr pre.length) =
      .ok (.next,receiver n j v m tr (pre.length+(puts xs i).length)) := by
  induction xs generalizing i old pre k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hn
    subst i
    cases k with
    | zero => omega
    | succ k => exact ⟨_,_,outputDone _ _ _ _ _ _⟩
  | cons x xs ih =>
    simp only [List.length_cons] at hn fuel
    let r : Row := #[868,i,0,x]
    let w : Row := #[869,i,x,0]
    obtain ⟨j,hj⟩ : ∃ j, k = j+8 := ⟨k-8,by omega⟩
    subst k
    dsimp only
    cases x with
    | zero =>
      refine ⟨i,0,outputStop _ _ _ j _ _ _ (by omega) ?_⟩
      exact traceHead pre post r
    | succ x =>
      obtain ⟨u,v,hh⟩ := ih (i+1) (x+1) (j+7) (pre ++ [r,w])
        (by omega) (fun y hy => ok y (by simp [hy])) (by omega)
      have ack : (pre ++ r :: w :: (puts xs (i+1) ++ post)).toArray[pre.length+1]? = some w := by
        simpa only [List.length_append,List.length_singleton,List.append_assoc,
          List.cons_append,List.nil_append] using
          traceHead (pre ++ [r]) (puts xs (i+1) ++ post) w
      refine ⟨u,v,?_⟩
      refine Eq.trans (outputStep n i old (x+1) j _ m _ (by omega) nn (ok _ (by simp))
        (by omega) (traceHead pre (w :: (puts xs (i+1) ++ post)) r) ack) ?_
      simpa only [puts,r,w,List.length_append,List.length_cons,List.length_nil,
        List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc,
        Nat.add_zero, Nat.zero_add, show 1+(1+(puts xs (i+1)).length) =
          (puts xs (i+1)).length+(1+1) by omega] using hh

#print axioms readAll
#print axioms sendAll
#print axioms outputAll
end QueueBridge
