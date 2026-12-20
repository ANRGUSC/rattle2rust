import Image
open Lean Embedded Image

namespace OpenApp

structure Label where
  pc : Nat
  name : String
deriving FromJson

-- Only the sketch's own text can execute. Imports are atomic calls to the
-- caller's device model. The linked test stubs are never fetched in this mode.
structure App where
  code : Table
  first : Nat
  limit : Nat
  entries : Array Label
  imports : Array Label
deriving FromJson

def inText (a : App) (pc : Nat) : Bool := a.first ≤ pc && pc < a.limit && pc % 4 == 0

def audited (a : App) : Bool :=
  valid a.code && a.first >= 65536 && a.first < a.limit &&
    a.first % 4 == 0 && a.limit % 4 == 0 && a.limit <= 65536 + 4*a.code.size &&
    a.entries.any (·.name == "_Z5setupv") && a.entries.any (·.name == "_Z4loopv") &&
    a.entries.all (fun x => inText a x.pc) &&
    a.imports.all (fun x => x.pc >= a.limit && x.pc < 65536+4*a.code.size &&
      x.pc % 4 == 0 && !x.name.isEmpty &&
      (a.imports.filter (·.pc == x.pc)).size == 1)

-- 32 integer registers plus PC per task. All tasks see the same data memory.
structure World (D : Type) where
  threads : Array (Array Nat)
  mem : Array Nat
  device : D

abbrev Service (D I : Type) :=
  I → Nat → String → World D → Except String (World D)

abbrev Core := Machine → Except String Machine

def tick (a : App) (cpu : Core) (host : Service D I)
    (input : I) (id : Nat) (s : World D) : Except String (World D) := do
  let some frame := s.threads[id]? | throw "task"
  unless frame.size == 33 && frame[0]! == 0 && s.mem.size == 131072 do throw "state"
  let pc := frame[32]!
  if inText a pc then
    let out ← cpu { mem := frame ++ s.mem }
    unless out.mem.size == 131105 && out.mem[0]! == 0 do throw "registers"
    return {s with threads := s.threads.set! id (out.mem.extract 0 33),
                   mem := out.mem.extract 33 131105}
  let some label := a.imports.find? (·.pc == pc) | throw "unresolved PC"
  host input id label.name s

-- The scheduler can use the entire current machine state. It can choose a
-- different execution engine on each tick, even in the middle of a task.
abbrev Schedule (D I : Type) := I → World D → Nat
abbrev Mode (D I : Type) := I → World D → Bool

def history (a : App) (left right : Core) (switch : Mode D I)
    (host : Service D I) (pick : Schedule D I) (obs : World D → O) :
    List I → World D → List O × Except String (World D)
  | [], s => ([], .ok s)
  | i::xs, s =>
    match tick a (if switch i s then right else left) host i (pick i s) s with
    | .error e => ([], .error e)
    | .ok t =>
      let (ys, r) := history a left right switch host pick obs xs t
      (obs t :: ys, r)

def direct (a : App) (p : Prog) (fuel : Nat) := step p (execute fuel) (raw a.code)
def lowered (a : App) (p : Prog) (fuel : Nat) := step p (compiled fuel) (translated a.code)

theorem lockstep (a : App) (ok : audited a = true) (p : Prog) (fuel : Nat) :
    direct a p fuel = lowered a p fuel := by
  simp only [audited, Bool.and_eq_true] at ok
  have h : valid a.code = true := ok.1.1.1.1.1.1.1.1.1
  rw [direct,lowered,same,everyPC a.code h]

theorem migrate (a : App) (ok : audited a = true) (p : Prog) (fuel : Nat)
    (switch : Mode D I) (host : Service D I) (pick : Schedule D I)
    (obs : World D → O) (xs : List I) (s : World D) :
    history a (direct a p fuel) (lowered a p fuel) switch host pick obs xs s =
    history a (direct a p fuel) (direct a p fuel) (fun _ _ => false) host pick obs xs s := by
  rw [← lockstep a ok]
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp only [history,ite_self]
    split <;> simp [ih]

def parse (src : String) : Array App :=
  ((Json.parse src >>= fromJson? : Except String (Array App)).toOption).getD #[]

def checked (src : String) := (parse src).size == 100 && (parse src).all audited

theorem allApps (src : String) (ok : checked src = true) (i : Fin 100)
    (p : Prog) (fuel : Nat) (switch : Mode D I) (host : Service D I) (pick : Schedule D I)
    (obs : World D → O) (xs : List I) (s : World D) :
    ∃ a, (parse src)[i.val]? = some a ∧
      history a (direct a p fuel) (lowered a p fuel) switch host pick obs xs s =
      history a (direct a p fuel) (direct a p fuel) (fun _ _ => false) host pick obs xs s := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true] at ok
  have h : i.val < (parse src).size := by rw [ok.1]; exact i.isLt
  exact ⟨(parse src)[i.val], by simp [h],
    migrate _ (ok.2 _ h) p fuel switch host pick obs xs s⟩

#print axioms allApps
end OpenApp
