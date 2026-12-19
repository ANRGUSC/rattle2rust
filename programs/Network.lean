import Concurrent
namespace Embedded.Network

-- Each tick may deliver to any subset of owners, including a broadcast.
-- The environment fixes the device replies. No owner reads another's memory.
variable {ι : Type}
abbrev Tick (ι : Type) := ι → Option Action

def step (handlers : ι → Event → Result → Result) (s : ι → Server)
    (tick : Tick ι) (i : ι) : Server :=
  match tick i with
  | none => s i
  | some a => drive (handlers i) (s i) a

def localActions (i : ι) (xs : List (Tick ι)) := xs.filterMap (fun t => t i)

theorem project (h : ι → Event → Result → Result) (s : ι → Server)
    (xs : List (Tick ι)) (i : ι) :
    xs.foldl (step h) s i = (localActions i xs).foldl (drive (h i)) (s i) := by
  induction xs generalizing s with
  | nil => rfl
  | cons t xs ih =>
    rw [List.foldl_cons, ih]
    cases ht : t i <;> simp [localActions,step,ht]

-- All interleavings with identical local action streams agree on the
-- complete server state, including unfinished work and rejected IRQ count.
theorem reorder (h : ι → Event → Result → Result) (s : ι → Server)
    (xs ys : List (Tick ι)) (eq : ∀ i, localActions i xs = localActions i ys) :
    xs.foldl (step h) s = ys.foldl (step h) s := by
  funext i
  rw [project,project,eq i]

theorem compiledNetwork (c : ι → Case) (fuel : ι → Nat) (s : ι → Server)
    (xs : List (Tick ι)) (i : ι) :
    let h := fun j => dispatch (compiled (fuel j)) (c j)
    flush (h i) (xs.foldl (step h) s i) =
      (observe (s i) (localActions i xs)).foldl
        (fun r e => dispatch (execute (fuel i)) (c i) e r)
        (flush (dispatch (execute (fuel i)) (c i)) (s i)) := by
  dsimp only
  rw [project]
  exact scheduled _ _ _ _

#print axioms reorder
#print axioms compiledNetwork
end Embedded.Network
