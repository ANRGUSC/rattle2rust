import History
namespace C3

-- The driver unlocks after pop and before invoking Rust. The single
-- consumer cannot poll or pop again until this dispatch finishes.
structure Driver where
  ring : Ring
  words : Words
  current : Option Bool

inductive Micro where
  | arrive (second : Bool)
  | take
  | dispatch
  | poll

def finish (d : Driver) : Machine :=
  match d.current with
  | none => ⟨d.ring,d.words⟩
  | some v => ⟨d.ring,(port d.words (.edge v)).1⟩

-- Disabled consumer actions stutter. The ISR can always run.
def micro (d : Driver) : Micro → Driver × Reports
  | .arrive v => ({d with ring := push d.ring v},[])
  | .take => if d.current.isSome || d.ring.used == 0 then (d,[]) else
      (⟨pop d.ring,d.words,some (d.ring.cell d.ring.head)⟩,[])
  | .dispatch => match d.current with
    | none => (d,[])
    | some v =>
      let p := port d.words (.edge v)
      (⟨d.ring,p.1,none⟩,p.2)
  | .poll => if d.current.isSome then (d,[]) else
      let p := port d.words .poll
      (⟨d.ring,p.1,none⟩,p.2)

def project (d : Driver) : Micro → List Action
  | .arrive v => [.interrupt v]
  | .dispatch => []
  | .take => if d.current.isSome then [] else [.consume]
  | .poll => if d.current.isSome then [] else [.check]

def schedule (d : Driver) : List Micro → List Action
  | [] => []
  | a::xs => project d a ++ schedule (micro d a).1 xs

theorem single (d : Driver) (a : Micro) :
    (finish (micro d a).1, (micro d a).2) =
    run hw (finish d) (project d a) := by
  rcases d with ⟨r,w,_ | v⟩ <;> cases a <;>
    simp [finish,micro,project,run,hw]
  · by_cases h : r.used = 0 <;> cases eq : r.cell r.head <;> simp [h,eq,port]
  · cases v <;> rfl

theorem chain (m : Machine) (a b : List Action) :
    run hw m (a ++ b) =
      ((run hw (run hw m a).1 b).1, (run hw m a).2 ++ (run hw (run hw m a).1 b).2) := by
  induction a generalizing m with
  | nil => rfl
  | cons x xs ih => simp [run,ih,List.append_assoc]

theorem preempt (d : Driver) (xs : List Micro) :
    (finish (run micro d xs).1, (run micro d xs).2) =
    run hw (finish d) (schedule d xs) := by
  induction xs generalizing d with
  | nil => rfl
  | cons a xs ih => simp only [schedule,chain,← single,← ih,run]

def start : Driver := ⟨initial.ring,initial.words,none⟩

theorem preemptReports (xs : List Micro) :
    (run micro start xs).2 =
      (run sketch {} (history empty (schedule start xs))).2 := by
  rw [← reports]
  exact congrArg Prod.snd (preempt start xs)

#print axioms preemptReports
end C3
