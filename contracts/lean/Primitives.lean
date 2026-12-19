-- The shared presentation uses a zero/successor carrier. The AnTT side
-- proves these equations on std.Nat after transport from Prim.Native.Nat.
namespace Portable
structure Recurrences where
  add : Nat → Nat → Nat
  sub : Nat → Nat → Nat
  mul : Nat → Nat → Nat
  quot : Nat → Nat → Nat
  rem : Nat → Nat → Nat
  eq : Nat → Nat → Bool
  le : Nat → Nat → Bool
  lt : Nat → Nat → Bool
  addition : ∀ x y, add x 0 = x ∧ add x (y+1) = (add x y).succ
  subtraction : ∀ x y, sub x 0 = x ∧ sub x (y+1) = (sub x y).pred
  multiplication : ∀ x y, mul x 0 = 0 ∧ mul x (y+1) = add (mul x y) x
  zero_divisor : ∀ x, quot x 0 = 0 ∧ rem x 0 = x
  euclidean : ∀ x y, 0 < y → add (rem x y) (mul y (quot x y)) = x ∧ rem x y < y
  comparisons : ∀ x y, (eq x y = true ↔ x = y) ∧ (le x y = true ↔ x ≤ y) ∧ (lt x y = true ↔ x < y)

namespace Recurrences
variable (r : Recurrences)

theorem add_unique (x y : Nat) : r.add x y = x + y := by
  induction y with
  | zero => exact (r.addition x 0).1
  | succ y ih => rw [(r.addition x y).2, ih]; rfl

theorem sub_unique (x y : Nat) : r.sub x y = x - y := by
  induction y with
  | zero => exact (r.subtraction x 0).1
  | succ y ih => rw [(r.subtraction x y).2, ih, Nat.sub_succ]

theorem mul_unique (x y : Nat) : r.mul x y = x * y := by
  induction y with
  | zero => exact (r.multiplication x 0).1
  | succ y ih => rw [(r.multiplication x y).2, r.add_unique, ih, Nat.mul_succ]

theorem divmod_unique (x y : Nat) : r.quot x y = x / y ∧ r.rem x y = x % y := by
  by_cases h : y = 0
  · subst y
    simpa using r.zero_divisor x
  · have pos := Nat.pos_of_ne_zero h
    have spec := r.euclidean x y pos
    rw [r.add_unique, r.mul_unique] at spec
    have p := (Nat.div_mod_unique pos).mpr spec
    exact ⟨p.1.symm, p.2.symm⟩

theorem decision (b : Bool) (p : Prop) [Decidable p] (h : b = true ↔ p) :
    b = decide p := by
  cases b <;> simp_all

-- No arithmetic preservation fields are assumed. Each is derived above.
def scalar (r : Recurrences) : ScalarModel where
  N := Nat
  B := Bool
  nat := id
  bit := id
  plus := r.add
  minus := r.sub
  times := r.mul
  divide := r.quot
  rem := r.rem
  eq := r.eq
  lt := r.lt
  le := r.le
  neg := fun x => cond x false true
  same := fun x y => cond x y (cond y false true)
  both := fun x y => cond x y false
  chooseN := cond
  chooseB := fun t x y => match t with | true => x | false => y
  faithful := fun _ _ h => h
  plus_ok := r.add_unique
  minus_ok := r.sub_unique
  times_ok := r.mul_unique
  divide_ok := fun x y => (r.divmod_unique x y).1
  rem_ok := fun x y => (r.divmod_unique x y).2
  eq_ok := by
    intro x y
    change r.eq x y = (x == y)
    rw [decision _ (x = y) (r.comparisons x y).1]
    apply Bool.eq_iff_iff.mpr; simp
  lt_ok := fun x y => decision _ _ (r.comparisons x y).2.2
  le_ok := fun x y => decision _ _ (r.comparisons x y).2.1
  neg_ok := by intro x; cases x <;> rfl
  same_ok := by intro x y; cases x <;> cases y <;> rfl
  both_ok := by intro x y; cases x <;> rfl
  chooseN_ok := by intro t x y; cases t <;> rfl
  chooseB_ok := by intro t x y; cases t <;> rfl

def canonical : Recurrences where
  add := Nat.add
  sub := Nat.sub
  mul := Nat.mul
  quot := Nat.div
  rem := Nat.mod
  eq := eqb
  le := leb
  lt := ltb
  addition := fun _ _ => ⟨rfl, rfl⟩
  subtraction := fun _ _ => ⟨rfl, rfl⟩
  multiplication := fun _ _ => ⟨rfl, rfl⟩
  zero_divisor := fun x => ⟨Nat.div_zero x, Nat.mod_zero x⟩
  euclidean := fun x y h => ⟨Nat.mod_add_div x y, Nat.mod_lt x h⟩
  comparisons := by intros; simp [eqb, leb, ltb]

theorem agrees (ns : Nat → Nat) (bs : Nat → Bool) (p : Formula) :
    r.scalar.run ns bs p = true ↔ holds ns bs p :=
  (r.scalar.transport ns bs p).trans (reflects ns bs p)
end Recurrences
end Portable
#print axioms Portable.Recurrences.scalar
#print axioms Portable.Recurrences.canonical
#print axioms Portable.Recurrences.agrees
