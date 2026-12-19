import Compile
open Lean
namespace Embedded

-- The C++ front end supplies an effect label (the program counter) and
-- its two destinations. The environment decides each guard. No assumptions
-- about independence or fairness of the decisions are needed.
structure Edge where
  yes : Nat
  no : Nat
deriving FromJson

structure Graph where
  slots : Nat
  body : Cmd
  edges : Array Edge
deriving FromJson

def words (pc : Nat) := #[pc] ++ Array.replicate 127 (0 : Nat)

def successor (g : Graph) (pc : Nat) (bit : Bool) : Nat :=
  match g.edges[pc]? with
  | none => 0
  | some e => if bit then e.yes else e.no

def transition (g : Graph) (mem : Array Nat) (bit : Bool) : Except String (Array Nat) := do
  let some pc := mem[0]? | throw "missing pc"
  let trace := if pc == 0 then #[] else #[#[801,pc,0,if bit then 1 else 0]]
  let reg := #[1,0] ++ Array.replicate (g.slots-2) 0
  let (flow,t) ← compiled 50000 g.body {mem,reg,trace}
  if t.pos != trace.size || flow != .next then throw "invalid transition"
  return t.mem

def edgeOK (g : Graph) (pc : Nat) (b : Bool) : Bool :=
  let next := successor g pc b
  next < g.edges.size && match transition g (words pc) b with
    | .ok a => a == words next
    | .error _ => false

def closed (g : Graph) : Bool :=
  g.edges.size > 0 && (List.range g.edges.size).all (fun i => edgeOK g i true && edgeOK g i false)

theorem good (g : Graph) (h : closed g = true) (pc : Nat) (hp : pc < g.edges.size) (b : Bool) :
    successor g pc b < g.edges.size ∧
    transition g (words pc) b = .ok (words (successor g pc b)) := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have both := h.2 pc hp
  have ok : edgeOK g pc b = true := by
    cases b
    · exact both.2
    · exact both.1
  unfold edgeOK at ok
  cases he : transition g (words pc) b <;> simp [he] at ok ⊢
  exact ok

def walk (g : Graph) (mem : Array Nat) : List Bool → Except String (Array Nat)
 | [] => pure mem
 | b::bs => do walk g (← transition g mem b) bs

theorem allPaths (g : Graph) (h : closed g = true) (pc : Nat) (hp : pc < g.edges.size)
    (bits : List Bool) :
    walk g (words pc) bits = .ok (words (bits.foldl (successor g) pc)) := by
  induction bits generalizing pc with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨valid,e⟩ := good g h pc hp b
    rw [walk,e]
    exact ih _ valid

def parseGraph (text : String) : Except String Graph := Json.parse text >>= fromJson?
def certify (text : String) : Bool :=
  match parseGraph text with
  | .ok g => closed g
  | _ => false

def Agreement (text : String) : Prop :=
  ∃ g, parseGraph text = .ok g ∧ ∀ (pc : Nat), pc < g.edges.size →
    ∀ bits, walk g (words pc) bits = .ok (words (bits.foldl (successor g) pc))

theorem sound (text : String) (h : certify text = true) : Agreement text := by
  unfold certify at h
  cases e : parseGraph text with
  | error => simp [e] at h
  | ok g =>
    simp [e] at h
    exact ⟨g,e,allPaths g h⟩

#print axioms sound
end Embedded
