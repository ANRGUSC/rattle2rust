import Lean

/-! Normal LLVM successor edges and parallel assignments in the emitted Rattle subset.
    Operands are tagged register numbers (0), literals (1), or symbol numbers (2).
    All operands in a parallel assignment read the same incoming state. -/
namespace SSA
open Lean

abbrev Atom := Nat × Nat
abbrev Move := Nat × Atom
abbrev Write := Nat × Nat
abbrev Regs := Nat → Nat

structure Edge where
  source : Nat
  target : Nat
  phi : List Move
  reads : List Move
  writes : List Write
  deriving FromJson, Repr

def eval (r sym : Regs) (a : Atom) : Nat :=
  if a.1 == 0 then r a.2 else if a.1 == 1 then a.2 else sym a.2

def capture (f : Atom → Nat) (xs : List Move) : List Write :=
  xs.map fun (d, a) => (d, f a)

def resolve {α} (temps : List (Nat × α)) (ws : List Write) : List (Nat × Option α) :=
  ws.map fun (d, t) => (d, temps.lookup t)

def valid (e : Edge) : Bool :=
  e.source == e.target &&
  resolve e.reads e.writes == e.phi.map (fun (d, a) => (d, some a))

def commit (r : Regs) (writes : List Write) : Regs :=
  writes.foldl (fun acc w k => if k == w.1 then w.2 else acc k) r

def parallel (e : Edge) (r sym : Regs) : Nat × Regs :=
  (e.source, commit r (capture (eval r sym) e.phi))

def lowered (e : Edge) (r sym : Regs) : Nat × Regs :=
  let temps := capture (eval r sym) e.reads
  let ws := e.writes.map fun (d, t) => (d, (temps.lookup t).getD 0)
  (e.target, commit r ws)

theorem lookup_capture (f : Atom → Nat) (xs : List Move) (k : Nat) :
    (capture f xs).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, a⟩
    cases h : k == i <;> simp [capture, List.lookup_cons, h] at ih ⊢ <;> assumption

theorem edge_agreement (e : Edge) (h : valid e = true) (r sym : Regs) :
    lowered e r sym = parallel e r sym := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  have hw := congrArg
    (List.map (fun w : Nat × Option Atom => (w.1, (w.2.map (eval r sym)).getD 0))) h.2
  simp [resolve, List.map_map, Function.comp_def] at hw
  simp only [lowered, parallel, h.1, lookup_capture]
  simp [capture, hw]

/-- Between transfers an arbitrary shared computation may update the registers and
    symbols, choose any edge and install a stateful continuation, or stop.
    This factors out the separate validation obligation for block effects. -/
structure Step (State : Type) where
  index : Nat
  registers : Regs
  symbols : Regs
  resume : Nat × Regs → State

def run {State : Type} (book : List Edge) (body : State → Option (Step State))
    (transfer : Edge → Regs → Regs → Nat × Regs) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => match body s with
    | none => some s
    | some p => match book[p.index]? with
      | none => none
      | some e => run book body transfer n (p.resume (transfer e p.registers p.symbols))

theorem schedules {State : Type} (book : List Edge) (h : book.all valid = true)
    (body : State → Option (Step State)) (n : Nat) (s : State) :
    run book body lowered n s = run book body parallel n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    cases body s with
    | none => rfl
    | some p =>
      simp only
      cases atIndex : book[p.index]? with
      | none => rfl
      | some e =>
        have ok := List.all_eq_true.mp h e (List.mem_of_getElem? atIndex)
        simp [edge_agreement e ok, ih]

-- A swap reads both incoming values before either register changes.
private def swap : Edge := ⟨2,2,[(0,0,1),(1,0,0)],[(7,0,1),(9,0,0)],[(0,7),(1,9)]⟩
example : valid swap = true := by decide +kernel
example : valid {swap with target := 3} = false := by decide +kernel
example : valid {swap with writes := [(0,9),(1,7)]} = false := by decide +kernel
example : valid {swap with reads := [(7,0,1)]} = false := by decide +kernel

end SSA
