import Std

/- Logical event numbers 2 (button) and 1 (poll) after setup.
   Driver initialization establishes zeroed state. The SDK's critical
   sections are assumed to linearize push and pop. -/
namespace C3

inductive Input where
  | edge (second : Bool)
  | poll
deriving DecidableEq, Repr

abbrev Reports := List (Nat × UInt32)

structure Key where
  count : UInt32 := 0
  pending : Bool := false
deriving DecidableEq, Repr

structure Source where
  first : Key := {}
  second : Key := {}
deriving DecidableEq, Repr

def hit (k : Key) : Key := ⟨k.count + 1, true⟩
def report (pin : Nat) (k : Key) : Reports :=
  if k.pending then [(pin,k.count)] else []

def sketch (s : Source) : Input → Source × Reports
  | .edge false => ({s with first := hit s.first}, [])
  | .edge true => ({s with second := hit s.second}, [])
  | .poll => (⟨{s.first with pending := false},{s.second with pending := false}⟩,
      report 16 s.first ++ report 17 s.second)

-- The four live words in FunctionalInterruptStruct.rt.
structure Words where
  a : UInt32
  b : UInt32
  x : UInt32
  y : UInt32
deriving DecidableEq, Repr

def port (w : Words) : Input → Words × Reports
  | .edge false => (⟨w.a + 1,w.b,1,w.y⟩, [])
  | .edge true => (⟨w.a,w.b + 1,w.x,1⟩, [])
  | .poll =>
    let first := if w.x != 0 then [(16,w.a)] else []
    let second := if w.y != 0 then [(17,w.b)] else []
    (⟨w.a,w.b,0,0⟩,first ++ second)

def encode (s : Source) : Words :=
  ⟨s.first.count,s.second.count,if s.first.pending then 1 else 0,
    if s.second.pending then 1 else 0⟩

theorem step (s : Source) (i : Input) :
    port (encode s) i = (encode (sketch s i).1,(sketch s i).2) := by
  rcases s with ⟨⟨a,x⟩,⟨b,y⟩⟩
  cases i with
  | edge second => cases second <;> rfl
  | poll => cases x <;> cases y <;> rfl

def run {S I O : Type} (f : S → I → S × List O) (s : S) : List I → S × List O
  | [] => (s,[])
  | i::is =>
    let (t,out) := f s i
    let (u,rest) := run f t is
    (u,out ++ rest)

theorem compose {S T I O : Type} (f : S → I → S × List O)
    (g : T → I → T × List O) (enc : S → T)
    (one : ∀ s i, g (enc s) i = (enc (f s i).1,(f s i).2))
    (s : S) (xs : List I) :
    run g (enc s) xs = (enc (run f s xs).1,(run f s xs).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => simp only [run,one,ih]

theorem allInputs (s : Source) (xs : List Input) :
    run port (encode s) xs = (encode (run sketch s xs).1,(run sketch s xs).2) :=
  compose sketch port encode step s xs

-- Functional model of ring.h, with all 32 cells including stale ones.
structure Ring where
  cell : Nat → Bool
  head : Nat
  used : Nat
  lost : UInt32

def Rep (r : Ring) (q : List Bool) (drops : Nat) : Prop :=
  r.head < 32 ∧ r.used = q.length ∧ r.used ≤ 32 ∧
  r.lost = drops.toUInt32 ∧
  ∀ i (h : i < q.length), r.cell ((r.head+i)%32) = q[i]

def push (r : Ring) (v : Bool) : Ring :=
  if r.used == 32 then {r with lost := r.lost + 1} else
  {r with used := r.used + 1, cell := fun i => if i = (r.head+r.used)%32 then v else r.cell i}

def pop (r : Ring) : Ring :=
  if r.used == 0 then r else {r with head := (r.head+1)%32, used := r.used-1}

theorem accept {r q d} (h : Rep r q d) (small : q.length < 32) (v : Bool) :
    Rep (push r v) (q ++ [v]) d := by
  obtain ⟨hh,hu,hb,hd,hc⟩ := h
  have ne : r.used ≠ 32 := by omega
  simp only [push,beq_iff_eq,ne,if_false,Rep,List.length_append,List.length_singleton]
  refine ⟨hh,by omega,by omega,hd,?_⟩
  intro i hi
  by_cases lt : i < q.length
  · rw [List.getElem_append_left lt, if_neg (by omega)]
    exact hc i lt
  · have eq : i = q.length := by omega
    subst i
    simp [hu]

theorem overflow {r q d} (h : Rep r q d) (full : q.length = 32) (v : Bool) :
    Rep (push r v) q (d+1) := by
  obtain ⟨hh,hu,hb,hd,hc⟩ := h
  have eq : r.used = 32 := by omega
  simp only [push,beq_iff_eq,eq,if_true]
  unfold Rep
  exact ⟨hh,full.symm,Nat.le_refl 32,by simp [hd,Nat.toUInt32,UInt32.ofNat_add],hc⟩

theorem remove {r q d v} (h : Rep r (v::q) d) :
    r.cell r.head = v ∧ Rep (pop r) q d := by
  obtain ⟨hh,hu,hb,hd,hc⟩ := h
  constructor
  · simpa [Nat.mod_eq_of_lt hh] using hc 0 (by simp)
  · simp only [List.length_cons] at hu
    have ne : r.used ≠ 0 := by omega
    simp only [pop,beq_iff_eq,ne,if_false,Rep]
    refine ⟨by omega,by omega,by omega,hd,?_⟩
    intro i hi
    have eq : ((r.head+1)%32+i)%32 = (r.head+(i+1))%32 := by omega
    rw [eq]
    exact hc (i+1) (by simp; omega)


inductive Action where
 | interrupt (second : Bool)
 | consume
 | check

structure Machine where
  ring : Ring
  words : Words

structure Reference where
  queue : List Bool
  drops : Nat
  program : Source

def related (m : Machine) (s : Reference) : Prop :=
  Rep m.ring s.queue s.drops ∧ m.words = encode s.program

def hw (m : Machine) : Action → Machine × Reports
 | .interrupt v => (⟨push m.ring v,m.words⟩,[])
 | .consume =>
   if m.ring.used == 0 then (m,[]) else
   let p := port m.words (.edge (m.ring.cell m.ring.head))
   (⟨pop m.ring,p.1⟩,p.2)
 | .check =>
   let p := port m.words .poll
   (⟨m.ring,p.1⟩,p.2)

def refStep (s : Reference) : Action → Reference × Reports
 | .interrupt v =>
    if s.queue.length < 32 then ({s with queue := s.queue ++ [v]},[])
    else ({s with drops := s.drops+1},[])
 | .consume =>
    match s.queue with
    | [] => (s,[])
    | v::vs =>
      let p := sketch s.program (.edge v)
      (⟨vs,s.drops,p.1⟩,p.2)
 | .check =>
    let p := sketch s.program .poll
    ({s with program := p.1},p.2)

theorem simulate {m s} (h : related m s) (a : Action) :
    related (hw m a).1 (refStep s a).1 ∧ (hw m a).2 = (refStep s a).2 := by
  obtain ⟨h,e⟩ := h
  cases a with
  | interrupt v =>
    by_cases small : s.queue.length < 32
    · simp only [hw,refStep,small,if_true]
      exact ⟨⟨accept h small v,e⟩,trivial⟩
    · have full : s.queue.length = 32 := by
        have := h.2.1
        have := h.2.2.1
        omega
      simp only [hw,refStep,small,if_false]
      exact ⟨⟨overflow h full v,e⟩,trivial⟩
  | check =>
    simp only [hw,refStep,e,step]
    exact ⟨⟨h,rfl⟩,trivial⟩
  | consume =>
    have len := h.2.1
    cases eq : s.queue with
    | nil =>
      have zero : m.ring.used = 0 := by simp [len,eq]
      simp only [hw,refStep,eq,zero,beq_self_eq_true,if_true]
      exact ⟨⟨h,e⟩,trivial⟩
    | cons v vs =>
      rw [eq] at h len
      obtain ⟨front,after⟩ := remove h
      have ne : m.ring.used ≠ 0 := by simp [len]
      simp only [hw,refStep,eq,beq_iff_eq,ne,if_false,front,e,step]
      exact ⟨⟨after,rfl⟩,trivial⟩

theorem interleavings {m s} (h : related m s) (xs : List Action) :
    related (run hw m xs).1 (run refStep s xs).1 ∧
    (run hw m xs).2 = (run refStep s xs).2 := by
  induction xs generalizing m s with
  | nil => exact ⟨h,rfl⟩
  | cons i xs ih =>
    obtain ⟨rel,out⟩ := simulate h i
    obtain ⟨last,rest⟩ := ih rel
    simp only [run,out,rest]
    exact ⟨last,trivial⟩

def initial : Machine := ⟨⟨fun _ => false,0,0,0⟩,⟨0,0,0,0⟩⟩
def empty : Reference := ⟨[],0,{}⟩
theorem fromBoot (xs : List Action) :
    related (run hw initial xs).1 (run refStep empty xs).1 ∧
    (run hw initial xs).2 = (run refStep empty xs).2 :=
  interleavings (by simp [related,initial,empty,Rep,encode]) xs

#print axioms fromBoot
end C3
