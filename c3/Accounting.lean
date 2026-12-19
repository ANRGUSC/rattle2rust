import Preemption
namespace C3

def outstanding (d : Driver) : Nat :=
  d.ring.used + if d.current.isSome then 1 else 0

def arrivals : List Micro → Nat
  | [] => 0
  | .arrive _ :: xs => 1 + arrivals xs
  | _ :: xs => arrivals xs

def completed (d : Driver) : Micro → Nat
  | .dispatch => if d.current.isSome then 1 else 0
  | _ => 0

def rejected (d : Driver) : Micro → Nat
  | .arrive _ => if d.ring.used == 32 then 1 else 0
  | _ => 0

def total (count : Driver → Micro → Nat) (d : Driver) : List Micro → Nat
  | [] => 0
  | x :: xs => count d x + total count (micro d x).1 xs

theorem balance (d : Driver) (a : Micro) :
    outstanding d + arrivals [a] =
      completed d a + rejected d a + outstanding (micro d a).1 := by
  rcases d with ⟨r,w,_ | v⟩ <;> cases a <;>
    simp [outstanding,arrivals,completed,rejected,micro,push,pop] <;>
    first | omega | split <;> simp_all <;> omega

theorem conservation (d : Driver) (xs : List Micro) :
    outstanding d + arrivals xs =
      total completed d xs + total rejected d xs + outstanding (run micro d xs).1 := by
  induction xs generalizing d with
  | nil => simp [arrivals,total,run]
  | cons a xs ih =>
    have h := balance d a
    have k := ih (micro d a).1
    have e : arrivals (a::xs) = arrivals [a] + arrivals xs := by
      cases a <;> simp [arrivals]
    simp only [e,total,run]
    omega

theorem lossCounter (d : Driver) (xs : List Micro) :
    (run micro d xs).1.ring.lost = d.ring.lost + (total rejected d xs).toUInt32 := by
  induction xs generalizing d with
  | nil => simp [run,total]
  | cons a xs ih =>
    have h : (micro d a).1.ring.lost = d.ring.lost + (rejected d a).toUInt32 := by
      rcases d with ⟨r,w,_ | v⟩ <;> cases a <;>
        simp [micro,push,pop,rejected] <;> split <;> simp_all
    simp only [run,total,ih,h,Nat.toUInt32,UInt32.ofNat_add,UInt32.add_assoc]

#print axioms conservation
#print axioms lossCounter
end C3
