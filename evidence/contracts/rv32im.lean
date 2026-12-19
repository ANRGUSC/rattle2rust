import RV2Lean.Rules
-- Constructor names and arities are shared verbatim with Language.antt.
namespace Portable
inductive Number where
  | nLit (k : Nat)
  | nRef (i : Nat)
  | nPlus (a b : Number)
  | nMinus (a b : Number)
  | nTimes (a b : Number)
  | nDiv (a b : Number)
  | nRem (a b : Number)
  | nPick (i : Nat) (a b : Number)
open Number

inductive Flag where
  | bYes
  | bNo
  | bRef (i : Nat)
  | bNeg (a : Flag)
  | bSame (a b : Number)
  | bPick (test a b : Flag)
open Flag

inductive Formula where
  | pTop
  | pEqN (a b : Number)
  | pEqB (a b : Flag)
  | pLt (a b : Number)
  | pLe (a b : Number)
  | pBoth (a b : Formula)
  | pIff (a b : Formula)
open Formula

-- The computational equations below match the AnTT equations literally.
abbrev eqb (x y : Nat) : Bool := x == y
abbrev beq (x y : Bool) : Bool := x == y
abbrev ltb (x y : Nat) : Bool := decide (x < y)
abbrev leb (x y : Nat) : Bool := decide (x ≤ y)
abbrev not (b : Bool) : Bool := !b

def number (ns : Nat → Nat) (bs : Nat → Bool) : Number → Nat
  | nLit k => k
  | nRef i => ns i
  | nPlus a b => number ns bs a + number ns bs b
  | nMinus a b => number ns bs a - number ns bs b
  | nTimes a b => number ns bs a * number ns bs b
  | nDiv a b => number ns bs a / number ns bs b
  | nRem a b => number ns bs a % number ns bs b
  | nPick i a b => cond (bs i) (number ns bs a) (number ns bs b)

def flagValue (ns : Nat → Nat) (bs : Nat → Bool) : Flag → Bool
  | bYes => true
  | bNo => false
  | bRef i => bs i
  | bNeg a => not (flagValue ns bs a)
  | bSame a b => eqb (number ns bs a) (number ns bs b)
  | bPick t a b => cond (flagValue ns bs t) (flagValue ns bs a) (flagValue ns bs b)

def holds (ns : Nat → Nat) (bs : Nat → Bool) : Formula → Prop
  | pTop => True
  | pEqN a b => number ns bs a = number ns bs b
  | pEqB a b => flagValue ns bs a = flagValue ns bs b
  | pLt a b => number ns bs a < number ns bs b
  | pLe a b => number ns bs a ≤ number ns bs b
  | pBoth a b => holds ns bs a ∧ holds ns bs b
  | pIff a b => holds ns bs a ↔ holds ns bs b

inductive Mode where
  | partialRun
  | noPanic
  | totalRun

-- An obligation on a single observation, without a memory or scheduler model.
def outcome (m : Mode) (returned panicked : Prop) (post : Prop) : Prop :=
  match m with
  | .partialRun => returned → post
  | .noPanic => ¬panicked ∧ (returned → post)
  | .totalRun => returned ∧ ¬panicked ∧ post

theorem normalOutcome (m : Mode) (post : Prop) : outcome m True False post ↔ post := by
  cases m <;> simp [outcome]
end Portable
open Portable Portable.Number Portable.Flag Portable.Formula

namespace Portable
def accept (ns : Nat → Nat) (bs : Nat → Bool) : Formula → Bool
  | pTop => true
  | pEqN a b => eqb (number ns bs a) (number ns bs b)
  | pEqB a b => beq (flagValue ns bs a) (flagValue ns bs b)
  | pLt a b => ltb (number ns bs a) (number ns bs b)
  | pLe a b => leb (number ns bs a) (number ns bs b)
  | pBoth a b => accept ns bs a && accept ns bs b
  | pIff a b => beq (accept ns bs a) (accept ns bs b)

theorem reflects (ns : Nat → Nat) (bs : Nat → Bool) (p : Formula) :
    accept ns bs p = true ↔ holds ns bs p := by
  induction p with
  | pIff a b h k =>
    rw [accept, holds, ← h, ← k]
    cases accept ns bs a <;> cases accept ns bs b <;> decide
  | _ => simp_all [accept, holds, beq, eqb, ltb, leb]
end Portable
#print axioms Portable.reflects
#print axioms Portable.normalOutcome

namespace Portable
theorem flagDomain (n : Nat) : n < 2 ↔ ∃ b : Bool, b.toNat = n := by
  constructor
  · intro h
    have h' : n = 0 ∨ n = 1 := by omega
    rcases h' with h'|h'
    · exact ⟨false, h'.symm⟩
    · exact ⟨true, h'.symm⟩
  · rintro ⟨b,rfl⟩
    cases b <;> decide

theorem flagRoundTrip (b : Bool) : decide (b.toNat = 1) = b := by
  cases b <;> rfl
end Portable
#print axioms Portable.flagDomain
#print axioms Portable.flagRoundTrip

namespace Portable
/-- The only semantic assumptions for transporting the Boolean decision to a
second representation. No field mentions a formula or a whole contract. -/
structure ScalarModel where
  N : Type
  B : Type
  nat : Nat → N
  bit : Bool → B
  (plus minus times divide rem : N → N → N)
  (eq lt le : N → N → B)
  neg : B → B
  (same both : B → B → B)
  chooseN : B → N → N → N
  chooseB : B → B → B → B
  faithful : ∀ x y, bit x = bit y → x = y
  plus_ok : ∀ x y, plus (nat x) (nat y) = nat (x + y)
  minus_ok : ∀ x y, minus (nat x) (nat y) = nat (x - y)
  times_ok : ∀ x y, times (nat x) (nat y) = nat (x * y)
  divide_ok : ∀ x y, divide (nat x) (nat y) = nat (x / y)
  rem_ok : ∀ x y, rem (nat x) (nat y) = nat (x % y)
  eq_ok : ∀ x y, eq (nat x) (nat y) = bit (eqb x y)
  lt_ok : ∀ x y, lt (nat x) (nat y) = bit (ltb x y)
  le_ok : ∀ x y, le (nat x) (nat y) = bit (leb x y)
  neg_ok : ∀ x, neg (bit x) = bit (not x)
  same_ok : ∀ x y, same (bit x) (bit y) = bit (beq x y)
  both_ok : ∀ x y, both (bit x) (bit y) = bit (x && y)
  chooseN_ok : ∀ t x y, chooseN (bit t) (nat x) (nat y) = nat (cond t x y)
  chooseB_ok : ∀ t x y, chooseB (bit t) (bit x) (bit y) = bit (cond t x y)

namespace ScalarModel
-- A witness that the primitive laws are simultaneously satisfiable.
def standard : ScalarModel where
  N := Nat
  B := Bool
  nat := id
  bit := id
  plus := Nat.add
  minus := Nat.sub
  times := Nat.mul
  divide := Nat.div
  rem := Nat.mod
  eq := eqb
  lt := ltb
  le := leb
  neg := Portable.not
  same := beq
  both := Bool.and
  chooseN := cond
  chooseB := cond
  faithful := fun _ _ h => h
  plus_ok := fun _ _ => rfl
  minus_ok := fun _ _ => rfl
  times_ok := fun _ _ => rfl
  divide_ok := fun _ _ => rfl
  rem_ok := fun _ _ => rfl
  eq_ok := fun _ _ => rfl
  lt_ok := fun _ _ => rfl
  le_ok := fun _ _ => rfl
  neg_ok := fun _ => rfl
  same_ok := fun _ _ => rfl
  both_ok := fun _ _ => rfl
  chooseN_ok := fun _ _ _ => rfl
  chooseB_ok := fun _ _ _ => rfl

variable (m : ScalarModel) (ns : Nat → Nat) (bs : Nat → Bool)

def num : Number → m.N
  | nLit k => m.nat k
  | nRef i => m.nat (ns i)
  | nPlus a b => m.plus (num a) (num b)
  | nMinus a b => m.minus (num a) (num b)
  | nTimes a b => m.times (num a) (num b)
  | nDiv a b => m.divide (num a) (num b)
  | nRem a b => m.rem (num a) (num b)
  | nPick i a b => m.chooseN (m.bit (bs i)) (num a) (num b)

def flag : Flag → m.B
  | bYes => m.bit true
  | bNo => m.bit false
  | bRef i => m.bit (bs i)
  | bNeg a => m.neg (flag a)
  | bSame a b => m.eq (m.num ns bs a) (m.num ns bs b)
  | bPick t a b => m.chooseB (flag t) (flag a) (flag b)

def run : Formula → m.B
  | pTop => m.bit true
  | pEqN a b => m.eq (m.num ns bs a) (m.num ns bs b)
  | pEqB a b => m.same (m.flag ns bs a) (m.flag ns bs b)
  | pLt a b => m.lt (m.num ns bs a) (m.num ns bs b)
  | pLe a b => m.le (m.num ns bs a) (m.num ns bs b)
  | pBoth a b => m.both (run a) (run b)
  | pIff a b => m.same (run a) (run b)

theorem num_commutes (a : Number) : m.num ns bs a = m.nat (number ns bs a) := by
  induction a <;> simp_all [num, number, m.plus_ok, m.minus_ok, m.times_ok,
    m.divide_ok, m.rem_ok, m.chooseN_ok]

theorem flag_commutes (a : Flag) : m.flag ns bs a = m.bit (flagValue ns bs a) := by
  induction a <;> simp_all [flag, flagValue, num_commutes, m.eq_ok, m.neg_ok, m.chooseB_ok]

theorem commutes (p : Formula) : m.run ns bs p = m.bit (accept ns bs p) := by
  induction p <;> simp_all [run, accept, num_commutes, flag_commutes, m.eq_ok, m.lt_ok,
    m.le_ok, m.same_ok, m.both_ok]

theorem transport (p : Formula) : m.run ns bs p = m.bit true ↔ accept ns bs p = true := by
  rw [commutes]
  exact ⟨m.faithful _ _, congrArg m.bit⟩
end ScalarModel
end Portable
#print axioms Portable.ScalarModel.standard
#print axioms Portable.ScalarModel.transport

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

namespace Archive_Cert_checks_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 be498a195cbf58fde4ade05ed8f6a61791e9a18dfd114a62c28bbbca910b643b  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_checks_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x93, 0x15, 0x15, 0x00),
    (0x33, 0x85, 0xa5, 0x00),
    (0x13, 0x05, 0x85, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 slli 11, 10, 1 -/ fun s => setReg s 11 ((read s 10) * 2^1),
    /- 80010004 add 10, 11, 10 -/ fun s => setReg s 10 ((read s 11) + (read s 10)),
    /- 80010008 addi 10, 10, 8 -/ fun s => setReg s 10 (addImm (read s 10) 8),
    /- 8001000c jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.slli 11 10 1, .add 10 11 10, .addi 10 10 8, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a1 := mask ((mask x) * 2^1)
  let a0 := mask (a1 + (mask x))
  let a0 := mask (addImm a0 8)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a1 := mask (mask ((mask x) * 2^1))
    let a0 := mask (mask (a1 + (mask x)))
    let a0 := mask (mask (addImm a0 8))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 4)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 11 ((mask x) * 2^1))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := next (write s1 10 ((mask (mask ((mask x) * 2^1))) + (mask x)))
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
  let s3 : State := next (write s2 10 (addImm (mask (mask ((mask (mask ((mask x) * 2^1))) + (mask x)))) 8))
  rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by rfl)]
  let s4 : State := {s3 with pc := 0}
  rw [advance 0x8001000c 3 s4 rfl rfl (by decide) (by rfl) (by exact ret_zero s3 rfl)]
  rfl

end Cert_checks_rv32im

#print axioms Cert_checks_rv32im.correspondence
#print axioms Cert_checks_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_checks_rv32im
def source (x y z : WordR) : Nat := ((((((x.val * 3) + 10) - 2) / 1) + ((((x.val * 3) + 10) - 2) % 1)) + (0 - 0))
theorem inhabited : ∃ x y z : WordR, (x.val < 1000) := by
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (x.val < 1000)) :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [rOr, Nat.or_comm] <;> rfl)
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (x.val < 1000)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v = (x.val * 3 + 8))) := by
  refine ⟨source x y z, application x y z s h0, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_checks_rv32im


namespace Cert_checks_rv32im
def checks_domain_tree : Formula := (pLt (nRef 1) (nLit 1000))
def checks_domain (arg0 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (0)) (fun index => false) checks_domain_tree = true
theorem checks_domain_reflects (arg0 : Nat) :
    checks_domain arg0 ↔ holds (fun index => cond (index == 1) (arg0) (0)) (fun index => false) checks_domain_tree :=
  reflects _ _ _
def checks_domain_model (m : ScalarModel) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (0)) (fun index => false) checks_domain_tree = m.bit true
theorem checks_domain_transport (m : ScalarModel) (arg0 : Nat) :
    checks_domain_model m arg0 ↔ checks_domain arg0 :=
  m.transport _ _ _
#print axioms checks_domain_transport
#print axioms checks_domain_reflects

def checks_relation_tree : Formula := (pEqN (nRef 0) (nPlus (nTimes (nRef 1) (nLit 3)) (nLit 8)))
def checks_relation (result : Nat) (arg0 : Nat) : Prop := accept (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) checks_relation_tree = true
theorem checks_relation_reflects (result : Nat) (arg0 : Nat) :
    checks_relation result arg0 ↔ holds (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) checks_relation_tree :=
  reflects _ _ _
def checks_relation_model (m : ScalarModel) (result : Nat) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) checks_relation_tree = m.bit true
theorem checks_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Nat) :
    checks_relation_model m result arg0 ↔ checks_relation result arg0 :=
  m.transport _ _ _
#print axioms checks_relation_transport
#print axioms checks_relation_reflects

def inputDomain (x y z : WordR) : Prop := (checks_domain x.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := checks_relation v x.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (((x.val < 1000))) := by
  simp [inputDomain, checks_domain, checks_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    outputRelation x y z v ↔ ((v = (x.val * 3 + 8))) := by
  unfold outputRelation
  rw [checks_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, checks_relation_tree]

  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have h0 := legacyPre
  have hpost : ∀ v, v = source x y z → ((v = (x.val * 3 + 8))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2^32 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s h0, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((checks_domain_model m x.val)) ↔ (((x.val < 1000))) := by
  rw [checks_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    checks_relation_model m v x.val ↔ ((v = (x.val * 3 + 8))) := by
  rw [checks_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (checks_domain_model m x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ checks_relation_model m v x.val := by
  rw [checks_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [checks_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((checks_domain_model r.scalar x.val)) ↔ (((x.val < 1000))) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    checks_relation_model r.scalar v x.val ↔ ((v = (x.val * 3 + 8))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (checks_domain_model r.scalar x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ checks_relation_model r.scalar v x.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .totalRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .totalRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_checks_rv32im

end Archive_Cert_checks_rv32im
namespace Archive_Cert_is_at_most_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 f1a1a506aba89ea76551b6d46c48bd4d1783dacbc46320eb2372e24e20ef4abc  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_is_at_most_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x33, 0xb5, 0xa5, 0x00),
    (0x13, 0x45, 0x15, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 sltu 10, 11, 10 -/ fun s => setReg s 10 (if (read s 11) < (read s 10) then 1 else 0),
    /- 80010004 xori 10, 10, 1 -/ fun s => setReg s 10 ((read s 10) ^^^ unsigned 1),
    /- 80010008 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.sltu 10 11 10, .xori 10 10 1, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a0 := mask (if (mask y) < (mask x) then 1 else 0)
  let a0 := mask (a0 ^^^ unsigned 1)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask (if (mask y) < (mask x) then 1 else 0))
    let a0 := mask (mask (a0 ^^^ unsigned 1))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 3)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 10 (if (mask y) < (mask x) then 1 else 0))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := next (write s1 10 ((mask (mask (if (mask y) < (mask x) then 1 else 0))) ^^^ unsigned 1))
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
  let s3 : State := {s2 with pc := 0}
  rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by exact ret_zero s2 rfl)]
  rfl

end Cert_is_at_most_rv32im

#print axioms Cert_is_at_most_rv32im.correspondence
#print axioms Cert_is_at_most_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_is_at_most_rv32im
def source (x y z : WordR) : Nat := (if (x.val ≤ y.val) then 1 else 0)
theorem application (x y z : WordR) (s : State)  :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [rOr, Nat.or_comm] <;> rfl)
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State)  :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ (((v = 1) ↔ (x.val ≤ y.val))) := by
  refine ⟨source x y z, application x y z s , ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_is_at_most_rv32im


namespace Cert_is_at_most_rv32im
def is_at_most_domain_tree : Formula := pTop
def is_at_most_domain (arg0 : Nat) (arg1 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) is_at_most_domain_tree = true
theorem is_at_most_domain_reflects (arg0 : Nat) (arg1 : Nat) :
    is_at_most_domain arg0 arg1 ↔ holds (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) is_at_most_domain_tree :=
  reflects _ _ _
def is_at_most_domain_model (m : ScalarModel) (arg0 : Nat) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) is_at_most_domain_tree = m.bit true
theorem is_at_most_domain_transport (m : ScalarModel) (arg0 : Nat) (arg1 : Nat) :
    is_at_most_domain_model m arg0 arg1 ↔ is_at_most_domain arg0 arg1 :=
  m.transport _ _ _
#print axioms is_at_most_domain_transport
#print axioms is_at_most_domain_reflects

def is_at_most_relation_tree : Formula := (pIff (pEqB (bRef 0) bYes) (pLe (nRef 1) (nRef 2)))
def is_at_most_relation (result : Bool) (arg0 : Nat) (arg1 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) is_at_most_relation_tree = true
theorem is_at_most_relation_reflects (result : Bool) (arg0 : Nat) (arg1 : Nat) :
    is_at_most_relation result arg0 arg1 ↔ holds (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) is_at_most_relation_tree :=
  reflects _ _ _
def is_at_most_relation_model (m : ScalarModel) (result : Bool) (arg0 : Nat) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) is_at_most_relation_tree = m.bit true
theorem is_at_most_relation_transport (m : ScalarModel) (result : Bool) (arg0 : Nat) (arg1 : Nat) :
    is_at_most_relation_model m result arg0 arg1 ↔ is_at_most_relation result arg0 arg1 :=
  m.transport _ _ _
#print axioms is_at_most_relation_transport
#print axioms is_at_most_relation_reflects

def inputDomain (x y z : WordR) : Prop := (is_at_most_domain x.val y.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := is_at_most_relation (decide (v = 1)) x.val y.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (True) := by
  simp [inputDomain, is_at_most_domain, is_at_most_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2) :
    outputRelation x y z v ↔ (((v = 1) ↔ (x.val ≤ y.val))) := by
  unfold outputRelation
  rw [is_at_most_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, is_at_most_relation_tree]

  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have hpost : ∀ v, v = source x y z → (((v = 1) ↔ (x.val ≤ y.val))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s , bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((is_at_most_domain_model m x.val y.val)) ↔ (True) := by
  rw [is_at_most_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2) :
    is_at_most_relation_model m (decide (v = 1)) x.val y.val ↔ (((v = 1) ↔ (x.val ≤ y.val))) := by
  rw [is_at_most_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (is_at_most_domain_model m x.val y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ is_at_most_relation_model m (decide (v = 1)) x.val y.val := by
  rw [is_at_most_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [is_at_most_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((is_at_most_domain_model r.scalar x.val y.val)) ↔ (True) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2) :
    is_at_most_relation_model r.scalar (decide (v = 1)) x.val y.val ↔ (((v = 1) ↔ (x.val ≤ y.val))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (is_at_most_domain_model r.scalar x.val y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ is_at_most_relation_model r.scalar (decide (v = 1)) x.val y.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .partialRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .partialRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_is_at_most_rv32im

end Archive_Cert_is_at_most_rv32im
namespace Archive_Cert_is_at_least_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 20ad427b6a133155d465885fe2b6b0957b926da09a4ad5cc836103bd48c170cb  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_is_at_least_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x33, 0x35, 0xb5, 0x00),
    (0x13, 0x45, 0x15, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 sltu 10, 10, 11 -/ fun s => setReg s 10 (if (read s 10) < (read s 11) then 1 else 0),
    /- 80010004 xori 10, 10, 1 -/ fun s => setReg s 10 ((read s 10) ^^^ unsigned 1),
    /- 80010008 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.sltu 10 10 11, .xori 10 10 1, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a0 := mask (if (mask x) < (mask y) then 1 else 0)
  let a0 := mask (a0 ^^^ unsigned 1)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask (if (mask x) < (mask y) then 1 else 0))
    let a0 := mask (mask (a0 ^^^ unsigned 1))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 3)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 10 (if (mask x) < (mask y) then 1 else 0))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := next (write s1 10 ((mask (mask (if (mask x) < (mask y) then 1 else 0))) ^^^ unsigned 1))
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
  let s3 : State := {s2 with pc := 0}
  rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by exact ret_zero s2 rfl)]
  rfl

end Cert_is_at_least_rv32im

#print axioms Cert_is_at_least_rv32im.correspondence
#print axioms Cert_is_at_least_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_is_at_least_rv32im
def source (x y z : WordR) : Nat := (if (x.val ≥ y.val) then 1 else 0)
theorem application (x y z : WordR) (s : State)  :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [rOr, Nat.or_comm] <;> rfl)
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State)  :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ (((v = 1) ↔ (y.val ≤ x.val))) := by
  refine ⟨source x y z, application x y z s , ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_is_at_least_rv32im


namespace Cert_is_at_least_rv32im
def is_at_least_domain_tree : Formula := pTop
def is_at_least_domain (arg0 : Nat) (arg1 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) is_at_least_domain_tree = true
theorem is_at_least_domain_reflects (arg0 : Nat) (arg1 : Nat) :
    is_at_least_domain arg0 arg1 ↔ holds (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) is_at_least_domain_tree :=
  reflects _ _ _
def is_at_least_domain_model (m : ScalarModel) (arg0 : Nat) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) is_at_least_domain_tree = m.bit true
theorem is_at_least_domain_transport (m : ScalarModel) (arg0 : Nat) (arg1 : Nat) :
    is_at_least_domain_model m arg0 arg1 ↔ is_at_least_domain arg0 arg1 :=
  m.transport _ _ _
#print axioms is_at_least_domain_transport
#print axioms is_at_least_domain_reflects

def is_at_least_relation_tree : Formula := (pIff (pEqB (bRef 0) bYes) (pLe (nRef 2) (nRef 1)))
def is_at_least_relation (result : Bool) (arg0 : Nat) (arg1 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) is_at_least_relation_tree = true
theorem is_at_least_relation_reflects (result : Bool) (arg0 : Nat) (arg1 : Nat) :
    is_at_least_relation result arg0 arg1 ↔ holds (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) is_at_least_relation_tree :=
  reflects _ _ _
def is_at_least_relation_model (m : ScalarModel) (result : Bool) (arg0 : Nat) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) is_at_least_relation_tree = m.bit true
theorem is_at_least_relation_transport (m : ScalarModel) (result : Bool) (arg0 : Nat) (arg1 : Nat) :
    is_at_least_relation_model m result arg0 arg1 ↔ is_at_least_relation result arg0 arg1 :=
  m.transport _ _ _
#print axioms is_at_least_relation_transport
#print axioms is_at_least_relation_reflects

def inputDomain (x y z : WordR) : Prop := (is_at_least_domain x.val y.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := is_at_least_relation (decide (v = 1)) x.val y.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (True) := by
  simp [inputDomain, is_at_least_domain, is_at_least_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2) :
    outputRelation x y z v ↔ (((v = 1) ↔ (y.val ≤ x.val))) := by
  unfold outputRelation
  rw [is_at_least_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, is_at_least_relation_tree]

  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have hpost : ∀ v, v = source x y z → (((v = 1) ↔ (y.val ≤ x.val))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s , bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((is_at_least_domain_model m x.val y.val)) ↔ (True) := by
  rw [is_at_least_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2) :
    is_at_least_relation_model m (decide (v = 1)) x.val y.val ↔ (((v = 1) ↔ (y.val ≤ x.val))) := by
  rw [is_at_least_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (is_at_least_domain_model m x.val y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ is_at_least_relation_model m (decide (v = 1)) x.val y.val := by
  rw [is_at_least_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [is_at_least_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((is_at_least_domain_model r.scalar x.val y.val)) ↔ (True) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2) :
    is_at_least_relation_model r.scalar (decide (v = 1)) x.val y.val ↔ (((v = 1) ↔ (y.val ≤ x.val))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (is_at_least_domain_model r.scalar x.val y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ is_at_least_relation_model r.scalar (decide (v = 1)) x.val y.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .partialRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .partialRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_is_at_least_rv32im

end Archive_Cert_is_at_least_rv32im
namespace Archive_Cert_through_big_endian_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 5430c1987672be592356f73a67b7f6c2c4a7ab1d1a19581362fd0bbf1ac1f1c4  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_through_big_endian_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  (mask x)

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    (mask x)) := by
    simp only [scalar]
  rw [expansion]
  apply spec_of_observe (n := 1)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := {s0 with pc := 0}
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by exact ret_zero s0 rfl)]
  rfl

end Cert_through_big_endian_rv32im

#print axioms Cert_through_big_endian_rv32im.correspondence
#print axioms Cert_through_big_endian_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_through_big_endian_rv32im
def source (x y z : WordR) : Nat := x.val
theorem application (x y z : WordR) (s : State)  :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [rOr, Nat.or_comm] <;> rfl)
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State)  :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v = x.val)) := by
  refine ⟨source x y z, application x y z s , ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_through_big_endian_rv32im


namespace Cert_through_big_endian_rv32im
def through_big_endian_domain_tree : Formula := pTop
def through_big_endian_domain (arg0 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (0)) (fun index => false) through_big_endian_domain_tree = true
theorem through_big_endian_domain_reflects (arg0 : Nat) :
    through_big_endian_domain arg0 ↔ holds (fun index => cond (index == 1) (arg0) (0)) (fun index => false) through_big_endian_domain_tree :=
  reflects _ _ _
def through_big_endian_domain_model (m : ScalarModel) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (0)) (fun index => false) through_big_endian_domain_tree = m.bit true
theorem through_big_endian_domain_transport (m : ScalarModel) (arg0 : Nat) :
    through_big_endian_domain_model m arg0 ↔ through_big_endian_domain arg0 :=
  m.transport _ _ _
#print axioms through_big_endian_domain_transport
#print axioms through_big_endian_domain_reflects

def through_big_endian_relation_tree : Formula := (pEqN (nRef 0) (nRef 1))
def through_big_endian_relation (result : Nat) (arg0 : Nat) : Prop := accept (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) through_big_endian_relation_tree = true
theorem through_big_endian_relation_reflects (result : Nat) (arg0 : Nat) :
    through_big_endian_relation result arg0 ↔ holds (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) through_big_endian_relation_tree :=
  reflects _ _ _
def through_big_endian_relation_model (m : ScalarModel) (result : Nat) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) through_big_endian_relation_tree = m.bit true
theorem through_big_endian_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Nat) :
    through_big_endian_relation_model m result arg0 ↔ through_big_endian_relation result arg0 :=
  m.transport _ _ _
#print axioms through_big_endian_relation_transport
#print axioms through_big_endian_relation_reflects

def inputDomain (x y z : WordR) : Prop := (through_big_endian_domain x.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := through_big_endian_relation v x.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (True) := by
  simp [inputDomain, through_big_endian_domain, through_big_endian_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    outputRelation x y z v ↔ ((v = x.val)) := by
  unfold outputRelation
  rw [through_big_endian_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, through_big_endian_relation_tree]

  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have hpost : ∀ v, v = source x y z → ((v = x.val)) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2^32 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s , bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((through_big_endian_domain_model m x.val)) ↔ (True) := by
  rw [through_big_endian_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    through_big_endian_relation_model m v x.val ↔ ((v = x.val)) := by
  rw [through_big_endian_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (through_big_endian_domain_model m x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ through_big_endian_relation_model m v x.val := by
  rw [through_big_endian_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [through_big_endian_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((through_big_endian_domain_model r.scalar x.val)) ↔ (True) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    through_big_endian_relation_model r.scalar v x.val ↔ ((v = x.val)) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (through_big_endian_domain_model r.scalar x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ through_big_endian_relation_model r.scalar v x.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .partialRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .partialRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_through_big_endian_rv32im

end Archive_Cert_through_big_endian_rv32im
namespace Archive_Cert_swap_halves_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 9c4af01ef7266bf4ad4345d483722150698508fcd7b6a9132b8802f0ed3d964c  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_swap_halves_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x93, 0x55, 0x05, 0x01),
    (0x13, 0x15, 0x05, 0x01),
    (0x33, 0x65, 0xb5, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 srli 11, 10, 16 -/ fun s => setReg s 11 ((read s 10) / 2^16),
    /- 80010004 slli 10, 10, 16 -/ fun s => setReg s 10 ((read s 10) * 2^16),
    /- 80010008 or 10, 10, 11 -/ fun s => setReg s 10 ((read s 10) ||| (read s 11)),
    /- 8001000c jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.srli 11 10 16, .slli 10 10 16, .or 10 10 11, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a1 := mask ((mask x) / 2^16)
  let a0 := mask ((mask x) * 2^16)
  let a0 := mask (a0 ||| a1)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a1 := mask (mask ((mask x) / 2^16))
    let a0 := mask (mask ((mask x) * 2^16))
    let a0 := mask (mask (a0 ||| a1))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 4)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 11 ((mask x) / 2^16))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := next (write s1 10 ((mask x) * 2^16))
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
  let s3 : State := next (write s2 10 ((mask (mask ((mask x) * 2^16))) ||| (mask (mask ((mask x) / 2^16)))))
  rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by rfl)]
  let s4 : State := {s3 with pc := 0}
  rw [advance 0x8001000c 3 s4 rfl rfl (by decide) (by rfl) (by exact ret_zero s3 rfl)]
  rfl

end Cert_swap_halves_rv32im

#print axioms Cert_swap_halves_rv32im.correspondence
#print axioms Cert_swap_halves_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_swap_halves_rv32im
def source (x y z : WordR) : Nat := (mask ((x.val * 2^(16 % 32)) ||| (x.val / 2^(32 - 16 % 32))))
theorem application (x y z : WordR) (s : State)  :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, if_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State)  :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v = (x.val % 65536 * 65536 + x.val / 65536))) := by
  refine ⟨source x y z, application x y z s , ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_swap_halves_rv32im


namespace Cert_swap_halves_rv32im
def swap_halves_domain_tree : Formula := pTop
def swap_halves_domain (arg0 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (0)) (fun index => false) swap_halves_domain_tree = true
theorem swap_halves_domain_reflects (arg0 : Nat) :
    swap_halves_domain arg0 ↔ holds (fun index => cond (index == 1) (arg0) (0)) (fun index => false) swap_halves_domain_tree :=
  reflects _ _ _
def swap_halves_domain_model (m : ScalarModel) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (0)) (fun index => false) swap_halves_domain_tree = m.bit true
theorem swap_halves_domain_transport (m : ScalarModel) (arg0 : Nat) :
    swap_halves_domain_model m arg0 ↔ swap_halves_domain arg0 :=
  m.transport _ _ _
#print axioms swap_halves_domain_transport
#print axioms swap_halves_domain_reflects

def swap_halves_relation_tree : Formula := (pEqN (nRef 0) (nPlus (nTimes (nRem (nRef 1) (nLit 65536)) (nLit 65536)) (nDiv (nRef 1) (nLit 65536))))
def swap_halves_relation (result : Nat) (arg0 : Nat) : Prop := accept (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) swap_halves_relation_tree = true
theorem swap_halves_relation_reflects (result : Nat) (arg0 : Nat) :
    swap_halves_relation result arg0 ↔ holds (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) swap_halves_relation_tree :=
  reflects _ _ _
def swap_halves_relation_model (m : ScalarModel) (result : Nat) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) swap_halves_relation_tree = m.bit true
theorem swap_halves_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Nat) :
    swap_halves_relation_model m result arg0 ↔ swap_halves_relation result arg0 :=
  m.transport _ _ _
#print axioms swap_halves_relation_transport
#print axioms swap_halves_relation_reflects

def inputDomain (x y z : WordR) : Prop := (swap_halves_domain x.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := swap_halves_relation v x.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (True) := by
  simp [inputDomain, swap_halves_domain, swap_halves_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    outputRelation x y z v ↔ ((v = (x.val % 65536 * 65536 + x.val / 65536))) := by
  unfold outputRelation
  rw [swap_halves_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, swap_halves_relation_tree]

  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have hpost : ∀ v, v = source x y z → ((v = (x.val % 65536 * 65536 + x.val / 65536))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2^32 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s , bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((swap_halves_domain_model m x.val)) ↔ (True) := by
  rw [swap_halves_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    swap_halves_relation_model m v x.val ↔ ((v = (x.val % 65536 * 65536 + x.val / 65536))) := by
  rw [swap_halves_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (swap_halves_domain_model m x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ swap_halves_relation_model m v x.val := by
  rw [swap_halves_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [swap_halves_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((swap_halves_domain_model r.scalar x.val)) ↔ (True) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    swap_halves_relation_model r.scalar v x.val ↔ ((v = (x.val % 65536 * 65536 + x.val / 65536))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (swap_halves_domain_model r.scalar x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ swap_halves_relation_model r.scalar v x.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .partialRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .partialRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_swap_halves_rv32im

end Archive_Cert_swap_halves_rv32im
namespace Archive_Cert_through_memory_order_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 5430c1987672be592356f73a67b7f6c2c4a7ab1d1a19581362fd0bbf1ac1f1c4  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_through_memory_order_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  (mask x)

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    (mask x)) := by
    simp only [scalar]
  rw [expansion]
  apply spec_of_observe (n := 1)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := {s0 with pc := 0}
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by exact ret_zero s0 rfl)]
  rfl

end Cert_through_memory_order_rv32im

#print axioms Cert_through_memory_order_rv32im.correspondence
#print axioms Cert_through_memory_order_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_through_memory_order_rv32im
def source (x y z : WordR) : Nat := x.val
theorem application (x y z : WordR) (s : State)  :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [rOr, Nat.or_comm] <;> rfl)
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State)  :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v = x.val)) := by
  refine ⟨source x y z, application x y z s , ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_through_memory_order_rv32im


namespace Cert_through_memory_order_rv32im
def through_memory_order_domain_tree : Formula := pTop
def through_memory_order_domain (arg0 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (0)) (fun index => false) through_memory_order_domain_tree = true
theorem through_memory_order_domain_reflects (arg0 : Nat) :
    through_memory_order_domain arg0 ↔ holds (fun index => cond (index == 1) (arg0) (0)) (fun index => false) through_memory_order_domain_tree :=
  reflects _ _ _
def through_memory_order_domain_model (m : ScalarModel) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (0)) (fun index => false) through_memory_order_domain_tree = m.bit true
theorem through_memory_order_domain_transport (m : ScalarModel) (arg0 : Nat) :
    through_memory_order_domain_model m arg0 ↔ through_memory_order_domain arg0 :=
  m.transport _ _ _
#print axioms through_memory_order_domain_transport
#print axioms through_memory_order_domain_reflects

def through_memory_order_relation_tree : Formula := (pEqN (nRef 0) (nRef 1))
def through_memory_order_relation (result : Nat) (arg0 : Nat) : Prop := accept (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) through_memory_order_relation_tree = true
theorem through_memory_order_relation_reflects (result : Nat) (arg0 : Nat) :
    through_memory_order_relation result arg0 ↔ holds (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) through_memory_order_relation_tree :=
  reflects _ _ _
def through_memory_order_relation_model (m : ScalarModel) (result : Nat) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) through_memory_order_relation_tree = m.bit true
theorem through_memory_order_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Nat) :
    through_memory_order_relation_model m result arg0 ↔ through_memory_order_relation result arg0 :=
  m.transport _ _ _
#print axioms through_memory_order_relation_transport
#print axioms through_memory_order_relation_reflects

def inputDomain (x y z : WordR) : Prop := (through_memory_order_domain x.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := through_memory_order_relation v x.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (True) := by
  simp [inputDomain, through_memory_order_domain, through_memory_order_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    outputRelation x y z v ↔ ((v = x.val)) := by
  unfold outputRelation
  rw [through_memory_order_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, through_memory_order_relation_tree]

  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have hpost : ∀ v, v = source x y z → ((v = x.val)) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2^32 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s , bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((through_memory_order_domain_model m x.val)) ↔ (True) := by
  rw [through_memory_order_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    through_memory_order_relation_model m v x.val ↔ ((v = x.val)) := by
  rw [through_memory_order_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (through_memory_order_domain_model m x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ through_memory_order_relation_model m v x.val := by
  rw [through_memory_order_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [through_memory_order_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((through_memory_order_domain_model r.scalar x.val)) ↔ (True) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    through_memory_order_relation_model r.scalar v x.val ↔ ((v = x.val)) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (through_memory_order_domain_model r.scalar x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ through_memory_order_relation_model r.scalar v x.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .totalRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .totalRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_through_memory_order_rv32im

end Archive_Cert_through_memory_order_rv32im
namespace Archive_Cert_has_flag_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 805cd1e3bb74b840aa7bf1e42125792b86a14f7a12f44dd16f2df372780f4edc  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_has_flag_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x63, 0x88, 0x05, 0x00),
    (0x33, 0x55, 0xb5, 0x02),
    (0x13, 0x75, 0x15, 0x00),
    (0x67, 0x80, 0x00, 0x00),
    (0x13, 0x05, 0x00, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 beq 11, 0, 16 -/ fun s => some (if (read s 11) = (read s 0) then branchOrTrap s 16 else next s),
    /- 80010004 divu 10, 10, 11 -/ fun s => setReg s 10 (if (read s 11) = 0 then modulus-1 else (read s 10) / (read s 11)),
    /- 80010008 andi 10, 10, 1 -/ fun s => setReg s 10 ((read s 10) &&& unsigned 1),
    /- 8001000c jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe),
    /- 80010010 addi 10, 0, 0 -/ fun s => setReg s 10 (addImm (read s 0) 0),
    /- 80010014 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.beq 11 0 16, .divu 10 10 11, .andi 10 10 1, .jalr 0 1 0, .addi 10 0 0, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  if (mask y) = 0 then
    let a0 := mask (addImm 0 0)
    a0
  else
    let a0 := mask (if (mask y) = 0 then modulus-1 else (mask x) / (mask y))
    let a0 := mask (a0 &&& unsigned 1)
    a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    if (mask y) = 0 then
      let a0 := mask (mask (addImm 0 0))
      a0
    else
      let a0 := mask (mask (if (mask y) = 0 then modulus-1 else (mask x) / (mask y)))
      let a0 := mask (mask (a0 &&& unsigned 1))
      a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 6)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  by_cases h0 : (mask y) = 0
  · rw [ite_eq_left h0]
    let s1 : State := {s0 with pc := 0x80010010}
    rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by change some (if (mask y) = 0 then branchOrTrap s0 16 else next s0) = _; rw [ite_eq_left h0, taken s0 2147549184 16 2147549200 rfl rfl rfl])]
    let s2 : State := next (write s1 10 (addImm 0 0))
    rw [advance 0x80010010 4 s2 rfl rfl (by decide) (by rfl) (by rfl)]
    let s3 : State := {s2 with pc := 0}
    rw [advance 0x80010014 5 s3 rfl rfl (by decide) (by rfl) (by exact ret_zero s2 rfl)]
    rfl
  · rw [ite_eq_right h0]
    let s1 : State := next s0
    rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by change some (if (mask y) = 0 then branchOrTrap s0 16 else next s0) = _; rw [ite_eq_right h0])]
    let s2 : State := next (write s1 10 (if (mask y) = 0 then modulus-1 else (mask x) / (mask y)))
    rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
    let s3 : State := next (write s2 10 ((mask (mask (if (mask y) = 0 then modulus-1 else (mask x) / (mask y)))) &&& unsigned 1))
    rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by rfl)]
    let s4 : State := {s3 with pc := 0}
    rw [advance 0x8001000c 3 s4 rfl rfl (by decide) (by rfl) (by exact ret_zero s3 rfl)]
    rfl

end Cert_has_flag_rv32im

#print axioms Cert_has_flag_rv32im.correspondence
#print axioms Cert_has_flag_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_has_flag_rv32im
def source (x y z : WordR) : Nat := (if (((x.val / y.val) % 2) = 1) then 1 else 0)
theorem inhabited : ∃ x y z : WordR, (0 < y.val) := by
  exact ⟨⟨0, by decide⟩, ⟨2147483648, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (0 < y.val)) :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, if_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (0 < y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v = (if x.val / y.val % 2 = 1 then 1 else 0))) := by
  refine ⟨source x y z, application x y z s h0, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_has_flag_rv32im


namespace Cert_has_flag_rv32im
def has_flag_domain_tree : Formula := (pLt (nLit 0) (nRef 2))
def has_flag_domain (arg0 : Nat) (arg1 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) has_flag_domain_tree = true
theorem has_flag_domain_reflects (arg0 : Nat) (arg1 : Nat) :
    has_flag_domain arg0 arg1 ↔ holds (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) has_flag_domain_tree :=
  reflects _ _ _
def has_flag_domain_model (m : ScalarModel) (arg0 : Nat) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => false) has_flag_domain_tree = m.bit true
theorem has_flag_domain_transport (m : ScalarModel) (arg0 : Nat) (arg1 : Nat) :
    has_flag_domain_model m arg0 arg1 ↔ has_flag_domain arg0 arg1 :=
  m.transport _ _ _
#print axioms has_flag_domain_transport
#print axioms has_flag_domain_reflects

def has_flag_relation_tree : Formula := (pEqB (bRef 0) (bSame (nRem (nDiv (nRef 1) (nRef 2)) (nLit 2)) (nLit 1)))
def has_flag_relation (result : Bool) (arg0 : Nat) (arg1 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) has_flag_relation_tree = true
theorem has_flag_relation_reflects (result : Bool) (arg0 : Nat) (arg1 : Nat) :
    has_flag_relation result arg0 arg1 ↔ holds (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) has_flag_relation_tree :=
  reflects _ _ _
def has_flag_relation_model (m : ScalarModel) (result : Bool) (arg0 : Nat) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 0) (result) (false)) has_flag_relation_tree = m.bit true
theorem has_flag_relation_transport (m : ScalarModel) (result : Bool) (arg0 : Nat) (arg1 : Nat) :
    has_flag_relation_model m result arg0 arg1 ↔ has_flag_relation result arg0 arg1 :=
  m.transport _ _ _
#print axioms has_flag_relation_transport
#print axioms has_flag_relation_reflects

def inputDomain (x y z : WordR) : Prop := (has_flag_domain x.val y.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := has_flag_relation (decide (v = 1)) x.val y.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (((0 < y.val))) := by
  simp [inputDomain, has_flag_domain, has_flag_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2) :
    outputRelation x y z v ↔ ((v = (if x.val / y.val % 2 = 1 then 1 else 0))) := by
  unfold outputRelation
  rw [has_flag_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, has_flag_relation_tree]

  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have h0 := legacyPre
  have hpost : ∀ v, v = source x y z → ((v = (if x.val / y.val % 2 = 1 then 1 else 0))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s h0, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((has_flag_domain_model m x.val y.val)) ↔ (((0 < y.val))) := by
  rw [has_flag_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2) :
    has_flag_relation_model m (decide (v = 1)) x.val y.val ↔ ((v = (if x.val / y.val % 2 = 1 then 1 else 0))) := by
  rw [has_flag_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (has_flag_domain_model m x.val y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ has_flag_relation_model m (decide (v = 1)) x.val y.val := by
  rw [has_flag_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [has_flag_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((has_flag_domain_model r.scalar x.val y.val)) ↔ (((0 < y.val))) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2) :
    has_flag_relation_model r.scalar (decide (v = 1)) x.val y.val ↔ ((v = (if x.val / y.val % 2 = 1 then 1 else 0))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (has_flag_domain_model r.scalar x.val y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ has_flag_relation_model r.scalar (decide (v = 1)) x.val y.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .totalRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .totalRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_has_flag_rv32im

end Archive_Cert_has_flag_rv32im
namespace Archive_Cert_word_above_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 a9f5bc323b1e66f20eaa71661a5484a90b54a89bacda26a98c1e42b3118ba4a1  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_word_above_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x93, 0x05, 0x85, 0xff),
    (0x33, 0x35, 0xb5, 0x00),
    (0x13, 0x05, 0xf5, 0xff),
    (0x33, 0x75, 0xb5, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 addi 11, 10, -8 -/ fun s => setReg s 11 (addImm (read s 10) (-8)),
    /- 80010004 sltu 10, 10, 11 -/ fun s => setReg s 10 (if (read s 10) < (read s 11) then 1 else 0),
    /- 80010008 addi 10, 10, -1 -/ fun s => setReg s 10 (addImm (read s 10) (-1)),
    /- 8001000c and 10, 10, 11 -/ fun s => setReg s 10 ((read s 10) &&& (read s 11)),
    /- 80010010 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.addi 11 10 (-8), .sltu 10 10 11, .addi 10 10 (-1), .and 10 10 11, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a1 := mask (addImm (mask x) (-8))
  let a0 := mask (if (mask x) < a1 then 1 else 0)
  let a0 := mask (addImm a0 (-1))
  let a0 := mask (a0 &&& a1)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a1 := mask (mask (addImm (mask x) (-8)))
    let a0 := mask (mask (if (mask x) < a1 then 1 else 0))
    let a0 := mask (mask (addImm a0 (-1)))
    let a0 := mask (mask (a0 &&& a1))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 5)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 11 (addImm (mask x) (-8)))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := next (write s1 10 (if (mask x) < (mask (mask (addImm (mask x) (-8)))) then 1 else 0))
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
  let s3 : State := next (write s2 10 (addImm (mask (mask (if (mask x) < (mask (mask (addImm (mask x) (-8)))) then 1 else 0))) (-1)))
  rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by rfl)]
  let s4 : State := next (write s3 10 ((mask (mask (addImm (mask (mask (if (mask x) < (mask (mask (addImm (mask x) (-8)))) then 1 else 0))) (-1)))) &&& (mask (mask (addImm (mask x) (-8))))))
  rw [advance 0x8001000c 3 s4 rfl rfl (by decide) (by rfl) (by rfl)]
  let s5 : State := {s4 with pc := 0}
  rw [advance 0x80010010 4 s5 rfl rfl (by decide) (by rfl) (by exact ret_zero s4 rfl)]
  rfl

end Cert_word_above_rv32im

#print axioms Cert_word_above_rv32im.correspondence
#print axioms Cert_word_above_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatSub (x : WordR) (k : Nat) (hk : k < 2^32) :
    let v := mask (addImm x.val (-(k:Int)))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - k := by
  dsimp only
  have hv : mask (addImm x.val (-(k:Int))) = if x.val < k then (2^32 + x.val - k) else x.val - k := by
    simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
    split <;> split <;> omega
  rw [hv]
  split
  · rw [if_pos (by omega : x.val < 2^32 + x.val - k)]
    change mask (0 &&& _) = _
    rw [Nat.zero_and, show x.val - k = 0 by omega]; rfl
  · rw [if_neg (by omega : ¬x.val < x.val - k)]
    exact fullMask ⟨x.val - k, by omega⟩
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_word_above_rv32im
def source (x y z : WordR) : Nat := (x.val - 8)
theorem application (x y z : WordR) (s : State)  :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (have hx : x.val = 0 ∨ x.val = 1 := by omega
             have hy : y.val = 0 ∨ y.val = 1 := by omega
             rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx, hy] <;> decide +kernel)
          | (apply rSatSub <;> decide)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State)  :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v = (x.val - 8))) := by
  refine ⟨source x y z, application x y z s , ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_word_above_rv32im


namespace Cert_word_above_rv32im
def word_above_domain_tree : Formula := pTop
def word_above_domain (arg0 : Nat) : Prop := accept (fun index => cond (index == 1) (arg0) (0)) (fun index => false) word_above_domain_tree = true
theorem word_above_domain_reflects (arg0 : Nat) :
    word_above_domain arg0 ↔ holds (fun index => cond (index == 1) (arg0) (0)) (fun index => false) word_above_domain_tree :=
  reflects _ _ _
def word_above_domain_model (m : ScalarModel) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (0)) (fun index => false) word_above_domain_tree = m.bit true
theorem word_above_domain_transport (m : ScalarModel) (arg0 : Nat) :
    word_above_domain_model m arg0 ↔ word_above_domain arg0 :=
  m.transport _ _ _
#print axioms word_above_domain_transport
#print axioms word_above_domain_reflects

def word_above_relation_tree : Formula := (pEqN (nRef 0) (nMinus (nRef 1) (nLit 8)))
def word_above_relation (result : Nat) (arg0 : Nat) : Prop := accept (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) word_above_relation_tree = true
theorem word_above_relation_reflects (result : Nat) (arg0 : Nat) :
    word_above_relation result arg0 ↔ holds (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) word_above_relation_tree :=
  reflects _ _ _
def word_above_relation_model (m : ScalarModel) (result : Nat) (arg0 : Nat) : Prop :=
  m.run (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => false) word_above_relation_tree = m.bit true
theorem word_above_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Nat) :
    word_above_relation_model m result arg0 ↔ word_above_relation result arg0 :=
  m.transport _ _ _
#print axioms word_above_relation_transport
#print axioms word_above_relation_reflects

def inputDomain (x y z : WordR) : Prop := (word_above_domain x.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := word_above_relation v x.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (True) := by
  simp [inputDomain, word_above_domain, word_above_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    outputRelation x y z v ↔ ((v = (x.val - 8))) := by
  unfold outputRelation
  rw [word_above_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, word_above_relation_tree]

  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have hpost : ∀ v, v = source x y z → ((v = (x.val - 8))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2^32 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s , bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((word_above_domain_model m x.val)) ↔ (True) := by
  rw [word_above_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    word_above_relation_model m v x.val ↔ ((v = (x.val - 8))) := by
  rw [word_above_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (word_above_domain_model m x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ word_above_relation_model m v x.val := by
  rw [word_above_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [word_above_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((word_above_domain_model r.scalar x.val)) ↔ (True) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    word_above_relation_model r.scalar v x.val ↔ ((v = (x.val - 8))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (word_above_domain_model r.scalar x.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ word_above_relation_model r.scalar v x.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .noPanic True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .noPanic _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_word_above_rv32im

end Archive_Cert_word_above_rv32im
namespace Archive_Cert_half_way_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 c44d41ddb9d0e55537e33b1f60a80f6fbf028370622657e5f53ee926a3295754  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_half_way_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x13, 0x15, 0x25, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 slli 10, 10, 2 -/ fun s => setReg s 10 ((read s 10) * 2^2),
    /- 80010004 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.slli 10 10 2, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a0 := mask ((mask x) * 2^2)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask ((mask x) * 2^2))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 2)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 10 ((mask x) * 2^2))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := {s1 with pc := 0}
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by exact ret_zero s1 rfl)]
  rfl

end Cert_half_way_rv32im

#print axioms Cert_half_way_rv32im.correspondence
#print axioms Cert_half_way_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_half_way_rv32im
def source (x y z : WordR) : Nat := (if (x.val = 1) then 4 else 0)
theorem inhabited : ∃ x y z : WordR, (x.val < 2) := by
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (x.val < 2)) :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (x.val < 2)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ (((v = (if (x.val = 1) then 4 else 0)) ∧ (v ≤ 4))) := by
  refine ⟨source x y z, application x y z s h0, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_half_way_rv32im


namespace Cert_half_way_rv32im
def half_way_domain_tree : Formula := pTop
def half_way_domain (arg0 : Bool) : Prop := accept (fun index => 0) (fun index => cond (index == 1) (arg0) (false)) half_way_domain_tree = true
theorem half_way_domain_reflects (arg0 : Bool) :
    half_way_domain arg0 ↔ holds (fun index => 0) (fun index => cond (index == 1) (arg0) (false)) half_way_domain_tree :=
  reflects _ _ _
def half_way_domain_model (m : ScalarModel) (arg0 : Bool) : Prop :=
  m.run (fun index => 0) (fun index => cond (index == 1) (arg0) (false)) half_way_domain_tree = m.bit true
theorem half_way_domain_transport (m : ScalarModel) (arg0 : Bool) :
    half_way_domain_model m arg0 ↔ half_way_domain arg0 :=
  m.transport _ _ _
#print axioms half_way_domain_transport
#print axioms half_way_domain_reflects

def half_way_relation_tree : Formula := (pBoth (pEqN (nRef 0) (nPick 1 (nLit 4) (nLit 0))) (pLe (nRef 0) (nLit 4)))
def half_way_relation (result : Nat) (arg0 : Bool) : Prop := accept (fun index => cond (index == 0) (result) (0)) (fun index => cond (index == 1) (arg0) (false)) half_way_relation_tree = true
theorem half_way_relation_reflects (result : Nat) (arg0 : Bool) :
    half_way_relation result arg0 ↔ holds (fun index => cond (index == 0) (result) (0)) (fun index => cond (index == 1) (arg0) (false)) half_way_relation_tree :=
  reflects _ _ _
def half_way_relation_model (m : ScalarModel) (result : Nat) (arg0 : Bool) : Prop :=
  m.run (fun index => cond (index == 0) (result) (0)) (fun index => cond (index == 1) (arg0) (false)) half_way_relation_tree = m.bit true
theorem half_way_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Bool) :
    half_way_relation_model m result arg0 ↔ half_way_relation result arg0 :=
  m.transport _ _ _
#print axioms half_way_relation_transport
#print axioms half_way_relation_reflects

def inputDomain (x y z : WordR) : Prop := (x.val < 2) ∧ (half_way_domain (decide (x.val = 1)))
def outputRelation (x y z : WordR) (v : Nat) : Prop := half_way_relation v (decide (x.val = 1))

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (((x.val < 2))) := by
  simp [inputDomain, half_way_domain, half_way_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    outputRelation x y z v ↔ (((v = (if (x.val = 1) then 4 else 0)) ∧ (v ≤ 4))) := by
  unfold outputRelation
  rw [half_way_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, half_way_relation_tree]
  all_goals by_cases hx : x.val = 1 <;> by_cases hy : y.val = 1 <;> simp_all
  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have h0 := legacyPre
  have hpost : ∀ v, v = source x y z → (((v = (if (x.val = 1) then 4 else 0)) ∧ (v ≤ 4))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2^32 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s h0, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((x.val < 2) ∧ (half_way_domain_model m (decide (x.val = 1)))) ↔ (((x.val < 2))) := by
  rw [half_way_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    half_way_relation_model m v (decide (x.val = 1)) ↔ (((v = (if (x.val = 1) then 4 else 0)) ∧ (v ≤ 4))) := by
  rw [half_way_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (half_way_domain_model m (decide (x.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ half_way_relation_model m v (decide (x.val = 1)) := by
  rw [half_way_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [half_way_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((x.val < 2) ∧ (half_way_domain_model r.scalar (decide (x.val = 1)))) ↔ (((x.val < 2))) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    half_way_relation_model r.scalar v (decide (x.val = 1)) ↔ (((v = (if (x.val = 1) then 4 else 0)) ∧ (v ≤ 4))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (half_way_domain_model r.scalar (decide (x.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ half_way_relation_model r.scalar v (decide (x.val = 1)) := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .totalRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .totalRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_half_way_rv32im

end Archive_Cert_half_way_rv32im
namespace Archive_Cert_lower_row_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 672b479bd0ff7c913a4d513ba8b50eb35389b70c65cb0e03265e0104c30e0c38  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_lower_row_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x63, 0x8a, 0x05, 0x00),
    (0x93, 0x05, 0xf5, 0xff),
    (0x33, 0x35, 0xb5, 0x00),
    (0x13, 0x05, 0xf5, 0xff),
    (0x33, 0x75, 0xb5, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 beq 11, 0, 20 -/ fun s => some (if (read s 11) = (read s 0) then branchOrTrap s 20 else next s),
    /- 80010004 addi 11, 10, -1 -/ fun s => setReg s 11 (addImm (read s 10) (-1)),
    /- 80010008 sltu 10, 10, 11 -/ fun s => setReg s 10 (if (read s 10) < (read s 11) then 1 else 0),
    /- 8001000c addi 10, 10, -1 -/ fun s => setReg s 10 (addImm (read s 10) (-1)),
    /- 80010010 and 10, 10, 11 -/ fun s => setReg s 10 ((read s 10) &&& (read s 11)),
    /- 80010014 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.beq 11 0 20, .addi 11 10 (-1), .sltu 10 10 11, .addi 10 10 (-1), .and 10 10 11, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  if (mask y) = 0 then
    (mask x)
  else
    let a1 := mask (addImm (mask x) (-1))
    let a0 := mask (if (mask x) < a1 then 1 else 0)
    let a0 := mask (addImm a0 (-1))
    let a0 := mask (a0 &&& a1)
    a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    if (mask y) = 0 then
      (mask x)
    else
      let a1 := mask (mask (addImm (mask x) (-1)))
      let a0 := mask (mask (if (mask x) < a1 then 1 else 0))
      let a0 := mask (mask (addImm a0 (-1)))
      let a0 := mask (mask (a0 &&& a1))
      a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 6)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  by_cases h0 : (mask y) = 0
  · rw [ite_eq_left h0]
    let s1 : State := {s0 with pc := 0x80010014}
    rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by change some (if (mask y) = 0 then branchOrTrap s0 20 else next s0) = _; rw [ite_eq_left h0, taken s0 2147549184 20 2147549204 rfl rfl rfl])]
    let s2 : State := {s1 with pc := 0}
    rw [advance 0x80010014 5 s2 rfl rfl (by decide) (by rfl) (by exact ret_zero s1 rfl)]
    rfl
  · rw [ite_eq_right h0]
    let s1 : State := next s0
    rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by change some (if (mask y) = 0 then branchOrTrap s0 20 else next s0) = _; rw [ite_eq_right h0])]
    let s2 : State := next (write s1 11 (addImm (mask x) (-1)))
    rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
    let s3 : State := next (write s2 10 (if (mask x) < (mask (mask (addImm (mask x) (-1)))) then 1 else 0))
    rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by rfl)]
    let s4 : State := next (write s3 10 (addImm (mask (mask (if (mask x) < (mask (mask (addImm (mask x) (-1)))) then 1 else 0))) (-1)))
    rw [advance 0x8001000c 3 s4 rfl rfl (by decide) (by rfl) (by rfl)]
    let s5 : State := next (write s4 10 ((mask (mask (addImm (mask (mask (if (mask x) < (mask (mask (addImm (mask x) (-1)))) then 1 else 0))) (-1)))) &&& (mask (mask (addImm (mask x) (-1))))))
    rw [advance 0x80010010 4 s5 rfl rfl (by decide) (by rfl) (by rfl)]
    let s6 : State := {s5 with pc := 0}
    rw [advance 0x80010014 5 s6 rfl rfl (by decide) (by rfl) (by exact ret_zero s5 rfl)]
    rfl

end Cert_lower_row_rv32im

#print axioms Cert_lower_row_rv32im.correspondence
#print axioms Cert_lower_row_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_lower_row_rv32im
def source (x y z : WordR) : Nat := (if (y.val = 1) then (x.val - 1) else x.val)
theorem inhabited : ∃ x y z : WordR, (y.val < 2) := by
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (y.val < 2)) :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (y.val < 2)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v ≤ x.val)) := by
  refine ⟨source x y z, application x y z s h0, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_lower_row_rv32im


namespace Cert_lower_row_rv32im
def lower_row_domain_tree : Formula := pTop
def lower_row_domain (arg0 : Nat) (arg1 : Bool) : Prop := accept (fun index => cond (index == 1) (arg0) (0)) (fun index => cond (index == 2) (arg1) (false)) lower_row_domain_tree = true
theorem lower_row_domain_reflects (arg0 : Nat) (arg1 : Bool) :
    lower_row_domain arg0 arg1 ↔ holds (fun index => cond (index == 1) (arg0) (0)) (fun index => cond (index == 2) (arg1) (false)) lower_row_domain_tree :=
  reflects _ _ _
def lower_row_domain_model (m : ScalarModel) (arg0 : Nat) (arg1 : Bool) : Prop :=
  m.run (fun index => cond (index == 1) (arg0) (0)) (fun index => cond (index == 2) (arg1) (false)) lower_row_domain_tree = m.bit true
theorem lower_row_domain_transport (m : ScalarModel) (arg0 : Nat) (arg1 : Bool) :
    lower_row_domain_model m arg0 arg1 ↔ lower_row_domain arg0 arg1 :=
  m.transport _ _ _
#print axioms lower_row_domain_transport
#print axioms lower_row_domain_reflects

def lower_row_relation_tree : Formula := (pLe (nRef 0) (nRef 1))
def lower_row_relation (result : Nat) (arg0 : Nat) (arg1 : Bool) : Prop := accept (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => cond (index == 2) (arg1) (false)) lower_row_relation_tree = true
theorem lower_row_relation_reflects (result : Nat) (arg0 : Nat) (arg1 : Bool) :
    lower_row_relation result arg0 arg1 ↔ holds (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => cond (index == 2) (arg1) (false)) lower_row_relation_tree :=
  reflects _ _ _
def lower_row_relation_model (m : ScalarModel) (result : Nat) (arg0 : Nat) (arg1 : Bool) : Prop :=
  m.run (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (0))) (fun index => cond (index == 2) (arg1) (false)) lower_row_relation_tree = m.bit true
theorem lower_row_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Nat) (arg1 : Bool) :
    lower_row_relation_model m result arg0 arg1 ↔ lower_row_relation result arg0 arg1 :=
  m.transport _ _ _
#print axioms lower_row_relation_transport
#print axioms lower_row_relation_reflects

def inputDomain (x y z : WordR) : Prop := (y.val < 2) ∧ (lower_row_domain x.val (decide (y.val = 1)))
def outputRelation (x y z : WordR) (v : Nat) : Prop := lower_row_relation v x.val (decide (y.val = 1))

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (((y.val < 2))) := by
  simp [inputDomain, lower_row_domain, lower_row_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    outputRelation x y z v ↔ ((v ≤ x.val)) := by
  unfold outputRelation
  rw [lower_row_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, lower_row_relation_tree]
  all_goals by_cases hx : x.val = 1 <;> by_cases hy : y.val = 1 <;> simp_all
  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have h0 := legacyPre
  have hpost : ∀ v, v = source x y z → ((v ≤ x.val)) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2^32 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s h0, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((y.val < 2) ∧ (lower_row_domain_model m x.val (decide (y.val = 1)))) ↔ (((y.val < 2))) := by
  rw [lower_row_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    lower_row_relation_model m v x.val (decide (y.val = 1)) ↔ ((v ≤ x.val)) := by
  rw [lower_row_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (y.val < 2) ∧ (lower_row_domain_model m x.val (decide (y.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ lower_row_relation_model m v x.val (decide (y.val = 1)) := by
  rw [lower_row_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [lower_row_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((y.val < 2) ∧ (lower_row_domain_model r.scalar x.val (decide (y.val = 1)))) ↔ (((y.val < 2))) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    lower_row_relation_model r.scalar v x.val (decide (y.val = 1)) ↔ ((v ≤ x.val)) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (y.val < 2) ∧ (lower_row_domain_model r.scalar x.val (decide (y.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ lower_row_relation_model r.scalar v x.val (decide (y.val = 1)) := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .totalRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .totalRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_lower_row_rv32im

end Archive_Cert_lower_row_rv32im
namespace Archive_Cert_alike_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 08ba1fd41bfc2a345e16fbc2e8b0dbbbb61f63cda64523a91ce216c185128fee  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_alike_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x33, 0x45, 0xb5, 0x00),
    (0x13, 0x45, 0x15, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 xor 10, 10, 11 -/ fun s => setReg s 10 ((read s 10) ^^^ (read s 11)),
    /- 80010004 xori 10, 10, 1 -/ fun s => setReg s 10 ((read s 10) ^^^ unsigned 1),
    /- 80010008 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.xor 10 10 11, .xori 10 10 1, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a0 := mask ((mask x) ^^^ (mask y))
  let a0 := mask (a0 ^^^ unsigned 1)
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask ((mask x) ^^^ (mask y)))
    let a0 := mask (mask (a0 ^^^ unsigned 1))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 3)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 10 ((mask x) ^^^ (mask y)))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := next (write s1 10 ((mask (mask ((mask x) ^^^ (mask y)))) ^^^ unsigned 1))
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
  let s3 : State := {s2 with pc := 0}
  rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by exact ret_zero s2 rfl)]
  rfl

end Cert_alike_rv32im

#print axioms Cert_alike_rv32im.correspondence
#print axioms Cert_alike_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatSub (x : WordR) (k : Nat) (hk : k < 2^32) :
    let v := mask (addImm x.val (-(k:Int)))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - k := by
  dsimp only
  have hv : mask (addImm x.val (-(k:Int))) = if x.val < k then (2^32 + x.val - k) else x.val - k := by
    simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
    split <;> split <;> omega
  rw [hv]
  split
  · rw [if_pos (by omega : x.val < 2^32 + x.val - k)]
    change mask (0 &&& _) = _
    rw [Nat.zero_and, show x.val - k = 0 by omega]; rfl
  · rw [if_neg (by omega : ¬x.val < x.val - k)]
    exact fullMask ⟨x.val - k, by omega⟩
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_alike_rv32im
def source (x y z : WordR) : Nat := (if (if (x.val = 1) then (y.val = 1) else (¬ (y.val = 1))) then 1 else 0)
theorem inhabited : ∃ x y z : WordR, (x.val < 2) ∧ (y.val < 2) := by
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (x.val < 2)) (h1 : (y.val < 2)) :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (have hx : x.val = 0 ∨ x.val = 1 := by omega
             have hy : y.val = 0 ∨ y.val = 1 := by omega
             rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx, hy] <;> decide +kernel)
          | (apply rSatSub <;> decide)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (x.val < 2)) (h1 : (y.val < 2)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ (((v = 1) ↔ (if (x.val = 1) then (y.val = 1) else ¬ (y.val = 1)))) := by
  refine ⟨source x y z, application x y z s h0 h1, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_alike_rv32im


namespace Cert_alike_rv32im
def alike_domain_tree : Formula := pTop
def alike_domain (arg0 : Bool) (arg1 : Bool) : Prop := accept (fun index => 0) (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (false))) alike_domain_tree = true
theorem alike_domain_reflects (arg0 : Bool) (arg1 : Bool) :
    alike_domain arg0 arg1 ↔ holds (fun index => 0) (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (false))) alike_domain_tree :=
  reflects _ _ _
def alike_domain_model (m : ScalarModel) (arg0 : Bool) (arg1 : Bool) : Prop :=
  m.run (fun index => 0) (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (false))) alike_domain_tree = m.bit true
theorem alike_domain_transport (m : ScalarModel) (arg0 : Bool) (arg1 : Bool) :
    alike_domain_model m arg0 arg1 ↔ alike_domain arg0 arg1 :=
  m.transport _ _ _
#print axioms alike_domain_transport
#print axioms alike_domain_reflects

def alike_relation_tree : Formula := (pEqB (bRef 0) (bPick (bRef 1) (bRef 2) (bNeg (bRef 2))))
def alike_relation (result : Bool) (arg0 : Bool) (arg1 : Bool) : Prop := accept (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (false)))) alike_relation_tree = true
theorem alike_relation_reflects (result : Bool) (arg0 : Bool) (arg1 : Bool) :
    alike_relation result arg0 arg1 ↔ holds (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (false)))) alike_relation_tree :=
  reflects _ _ _
def alike_relation_model (m : ScalarModel) (result : Bool) (arg0 : Bool) (arg1 : Bool) : Prop :=
  m.run (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (false)))) alike_relation_tree = m.bit true
theorem alike_relation_transport (m : ScalarModel) (result : Bool) (arg0 : Bool) (arg1 : Bool) :
    alike_relation_model m result arg0 arg1 ↔ alike_relation result arg0 arg1 :=
  m.transport _ _ _
#print axioms alike_relation_transport
#print axioms alike_relation_reflects

def inputDomain (x y z : WordR) : Prop := (x.val < 2) ∧ (y.val < 2) ∧ (alike_domain (decide (x.val = 1)) (decide (y.val = 1)))
def outputRelation (x y z : WordR) (v : Nat) : Prop := alike_relation (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1))

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (((x.val < 2)) ∧ ((y.val < 2))) := by
  simp [inputDomain, alike_domain, alike_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2) :
    outputRelation x y z v ↔ (((v = 1) ↔ (if (x.val = 1) then (y.val = 1) else ¬ (y.val = 1)))) := by
  unfold outputRelation
  rw [alike_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, alike_relation_tree]
  all_goals by_cases hx : x.val = 1 <;> by_cases hy : y.val = 1 <;> simp_all
  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  obtain ⟨h0, h1⟩ := legacyPre
  have hpost : ∀ v, v = source x y z → (((v = 1) ↔ (if (x.val = 1) then (y.val = 1) else ¬ (y.val = 1)))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s h0 h1, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((x.val < 2) ∧ (y.val < 2) ∧ (alike_domain_model m (decide (x.val = 1)) (decide (y.val = 1)))) ↔ (((x.val < 2)) ∧ ((y.val < 2))) := by
  rw [alike_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2) :
    alike_relation_model m (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1)) ↔ (((v = 1) ↔ (if (x.val = 1) then (y.val = 1) else ¬ (y.val = 1)))) := by
  rw [alike_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (y.val < 2) ∧ (alike_domain_model m (decide (x.val = 1)) (decide (y.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ alike_relation_model m (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1)) := by
  rw [alike_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [alike_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((x.val < 2) ∧ (y.val < 2) ∧ (alike_domain_model r.scalar (decide (x.val = 1)) (decide (y.val = 1)))) ↔ (((x.val < 2)) ∧ ((y.val < 2))) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2) :
    alike_relation_model r.scalar (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1)) ↔ (((v = 1) ↔ (if (x.val = 1) then (y.val = 1) else ¬ (y.val = 1)))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (y.val < 2) ∧ (alike_domain_model r.scalar (decide (x.val = 1)) (decide (y.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ alike_relation_model r.scalar (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1)) := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .totalRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .totalRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_alike_rv32im

end Archive_Cert_alike_rv32im
namespace Archive_Cert_only_if_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 62a57dba41bc519b94531908617d580561ffd52f8570937a3bea9938b3b2d756  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_only_if_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x33, 0x05, 0xa0, 0x40),
    (0x33, 0x75, 0xb5, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 sub 10, 0, 10 -/ fun s => setReg s 10 ((read s 0) + modulus - (read s 10)),
    /- 80010004 and 10, 10, 11 -/ fun s => setReg s 10 ((read s 10) &&& (read s 11)),
    /- 80010008 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.sub 10 0 10, .and 10 10 11, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  let a0 := mask (modulus + 0 - (mask x))
  let a0 := mask (a0 &&& (mask y))
  a0

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask (modulus + 0 - (mask x)))
    let a0 := mask (mask (a0 &&& (mask y)))
    a0) := by
    simp only [scalar, mask_mask]
  rw [expansion]
  apply spec_of_observe (n := 3)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 10 (modulus + 0 - (mask x)))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by exact sub_step s0 10 0 (mask x))]
  let s2 : State := next (write s1 10 ((mask (mask (modulus + 0 - (mask x)))) &&& (mask y)))
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by rfl)]
  let s3 : State := {s2 with pc := 0}
  rw [advance 0x80010008 2 s3 rfl rfl (by decide) (by rfl) (by exact ret_zero s2 rfl)]
  rfl

end Cert_only_if_rv32im

#print axioms Cert_only_if_rv32im.correspondence
#print axioms Cert_only_if_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_only_if_rv32im
def source (x y z : WordR) : Nat := (if (x.val = 1) then y.val else 0)
theorem inhabited : ∃ x y z : WordR, (x.val < 2) := by
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (x.val < 2)) :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (x.val < 2)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ ((v ≤ y.val)) := by
  refine ⟨source x y z, application x y z s h0, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_only_if_rv32im


namespace Cert_only_if_rv32im
def only_if_domain_tree : Formula := pTop
def only_if_domain (arg0 : Bool) (arg1 : Nat) : Prop := accept (fun index => cond (index == 2) (arg1) (0)) (fun index => cond (index == 1) (arg0) (false)) only_if_domain_tree = true
theorem only_if_domain_reflects (arg0 : Bool) (arg1 : Nat) :
    only_if_domain arg0 arg1 ↔ holds (fun index => cond (index == 2) (arg1) (0)) (fun index => cond (index == 1) (arg0) (false)) only_if_domain_tree :=
  reflects _ _ _
def only_if_domain_model (m : ScalarModel) (arg0 : Bool) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 2) (arg1) (0)) (fun index => cond (index == 1) (arg0) (false)) only_if_domain_tree = m.bit true
theorem only_if_domain_transport (m : ScalarModel) (arg0 : Bool) (arg1 : Nat) :
    only_if_domain_model m arg0 arg1 ↔ only_if_domain arg0 arg1 :=
  m.transport _ _ _
#print axioms only_if_domain_transport
#print axioms only_if_domain_reflects

def only_if_relation_tree : Formula := (pLe (nRef 0) (nRef 2))
def only_if_relation (result : Nat) (arg0 : Bool) (arg1 : Nat) : Prop := accept (fun index => cond (index == 0) (result) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 1) (arg0) (false)) only_if_relation_tree = true
theorem only_if_relation_reflects (result : Nat) (arg0 : Bool) (arg1 : Nat) :
    only_if_relation result arg0 arg1 ↔ holds (fun index => cond (index == 0) (result) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 1) (arg0) (false)) only_if_relation_tree :=
  reflects _ _ _
def only_if_relation_model (m : ScalarModel) (result : Nat) (arg0 : Bool) (arg1 : Nat) : Prop :=
  m.run (fun index => cond (index == 0) (result) (cond (index == 2) (arg1) (0))) (fun index => cond (index == 1) (arg0) (false)) only_if_relation_tree = m.bit true
theorem only_if_relation_transport (m : ScalarModel) (result : Nat) (arg0 : Bool) (arg1 : Nat) :
    only_if_relation_model m result arg0 arg1 ↔ only_if_relation result arg0 arg1 :=
  m.transport _ _ _
#print axioms only_if_relation_transport
#print axioms only_if_relation_reflects

def inputDomain (x y z : WordR) : Prop := (x.val < 2) ∧ (only_if_domain (decide (x.val = 1)) y.val)
def outputRelation (x y z : WordR) (v : Nat) : Prop := only_if_relation v (decide (x.val = 1)) y.val

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (((x.val < 2))) := by
  simp [inputDomain, only_if_domain, only_if_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    outputRelation x y z v ↔ ((v ≤ y.val)) := by
  unfold outputRelation
  rw [only_if_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, only_if_relation_tree]
  all_goals by_cases hx : x.val = 1 <;> by_cases hy : y.val = 1 <;> simp_all
  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have h0 := legacyPre
  have hpost : ∀ v, v = source x y z → ((v ≤ y.val)) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2^32 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s h0, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((x.val < 2) ∧ (only_if_domain_model m (decide (x.val = 1)) y.val)) ↔ (((x.val < 2))) := by
  rw [only_if_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    only_if_relation_model m v (decide (x.val = 1)) y.val ↔ ((v ≤ y.val)) := by
  rw [only_if_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (only_if_domain_model m (decide (x.val = 1)) y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ only_if_relation_model m v (decide (x.val = 1)) y.val := by
  rw [only_if_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [only_if_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((x.val < 2) ∧ (only_if_domain_model r.scalar (decide (x.val = 1)) y.val)) ↔ (((x.val < 2))) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2^32) :
    only_if_relation_model r.scalar v (decide (x.val = 1)) y.val ↔ ((v ≤ y.val)) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (only_if_domain_model r.scalar (decide (x.val = 1)) y.val)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2^32 ∧ only_if_relation_model r.scalar v (decide (x.val = 1)) y.val := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .noPanic True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .noPanic _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_only_if_rv32im

end Archive_Cert_only_if_rv32im
namespace Archive_Cert_alone_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 a4869a85399444fd24b534ef8fffa245032fde1cd653ca6049efaebf33364ffa  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_alone_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  (mask x)

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    (mask x)) := by
    simp only [scalar]
  rw [expansion]
  apply spec_of_observe (n := 1)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := {s0 with pc := 0}
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by exact ret_zero s0 rfl)]
  rfl

end Cert_alone_rv32im

#print axioms Cert_alone_rv32im.correspondence
#print axioms Cert_alone_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_alone_rv32im
def source (x y z : WordR) : Nat := (if (x.val = 1) then 1 else 0)
theorem inhabited : ∃ x y z : WordR, (x.val < 2) := by
  exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (x.val < 2)) :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (x.val < 2)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ (((v = 1) ↔ (x.val = 1))) := by
  refine ⟨source x y z, application x y z s h0, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_alone_rv32im


namespace Cert_alone_rv32im
def alone_domain_tree : Formula := pTop
def alone_domain (arg0 : Bool) : Prop := accept (fun index => 0) (fun index => cond (index == 1) (arg0) (false)) alone_domain_tree = true
theorem alone_domain_reflects (arg0 : Bool) :
    alone_domain arg0 ↔ holds (fun index => 0) (fun index => cond (index == 1) (arg0) (false)) alone_domain_tree :=
  reflects _ _ _
def alone_domain_model (m : ScalarModel) (arg0 : Bool) : Prop :=
  m.run (fun index => 0) (fun index => cond (index == 1) (arg0) (false)) alone_domain_tree = m.bit true
theorem alone_domain_transport (m : ScalarModel) (arg0 : Bool) :
    alone_domain_model m arg0 ↔ alone_domain arg0 :=
  m.transport _ _ _
#print axioms alone_domain_transport
#print axioms alone_domain_reflects

def alone_relation_tree : Formula := (pEqB (bRef 0) (bRef 1))
def alone_relation (result : Bool) (arg0 : Bool) : Prop := accept (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (false))) alone_relation_tree = true
theorem alone_relation_reflects (result : Bool) (arg0 : Bool) :
    alone_relation result arg0 ↔ holds (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (false))) alone_relation_tree :=
  reflects _ _ _
def alone_relation_model (m : ScalarModel) (result : Bool) (arg0 : Bool) : Prop :=
  m.run (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (false))) alone_relation_tree = m.bit true
theorem alone_relation_transport (m : ScalarModel) (result : Bool) (arg0 : Bool) :
    alone_relation_model m result arg0 ↔ alone_relation result arg0 :=
  m.transport _ _ _
#print axioms alone_relation_transport
#print axioms alone_relation_reflects

def inputDomain (x y z : WordR) : Prop := (x.val < 2) ∧ (alone_domain (decide (x.val = 1)))
def outputRelation (x y z : WordR) (v : Nat) : Prop := alone_relation (decide (v = 1)) (decide (x.val = 1))

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (((x.val < 2))) := by
  simp [inputDomain, alone_domain, alone_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2) :
    outputRelation x y z v ↔ (((v = 1) ↔ (x.val = 1))) := by
  unfold outputRelation
  rw [alone_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, alone_relation_tree]
  all_goals by_cases hx : x.val = 1 <;> by_cases hy : y.val = 1 <;> simp_all
  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  have h0 := legacyPre
  have hpost : ∀ v, v = source x y z → (((v = 1) ↔ (x.val = 1))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s h0, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((x.val < 2) ∧ (alone_domain_model m (decide (x.val = 1)))) ↔ (((x.val < 2))) := by
  rw [alone_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2) :
    alone_relation_model m (decide (v = 1)) (decide (x.val = 1)) ↔ (((v = 1) ↔ (x.val = 1))) := by
  rw [alone_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (alone_domain_model m (decide (x.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ alone_relation_model m (decide (v = 1)) (decide (x.val = 1)) := by
  rw [alone_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [alone_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((x.val < 2) ∧ (alone_domain_model r.scalar (decide (x.val = 1)))) ↔ (((x.val < 2))) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2) :
    alone_relation_model r.scalar (decide (v = 1)) (decide (x.val = 1)) ↔ (((v = 1) ↔ (x.val = 1))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (alone_domain_model r.scalar (decide (x.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ alone_relation_model r.scalar (decide (v = 1)) (decide (x.val = 1)) := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .partialRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .partialRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_alone_rv32im

end Archive_Cert_alone_rv32im
namespace Archive_Cert_latter_rv32im
-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 7db1ee52bbdeb0450ce207c73e0765a20b395137f8df89af5112dfa5e24f719b  file offset 4096

open Machine.RiscV RV2Lean
namespace Cert_latter_rv32im
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x80010000
  entry := 0x80010000
  text := [
    (0x13, 0x85, 0x05, 0x00),
    (0x67, 0x80, 0x00, 0x00) ]

def blocks : Plan := [
    /- 80010000 addi 10, 11, 0 -/ fun s => setReg s 10 (addImm (read s 11) 0),
    /- 80010004 jalr 0, 1, 0 -/ fun s => jump s 0 (addr s 1 0 &&& 0xfffffffe) ]

theorem checked : Valid image blocks := by
  apply validate [.addi 10 11 0, .jalr 0 1 0]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {stop fuel : Nat} {s t : State}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

/- Pure expression recovered by symbolic substitution of register assignments. -/
set_option linter.unusedVariables false in
def scalar (x y z : Nat) : Nat :=
  (mask y)

/-- Total, with arbitrary initial scratch registers, RAM and prior events.
    The continuation is address 0. All callee-saved registers are framed. -/
theorem scalar_correct (x y z : Nat) (s : State) :
    Correct image (enter image.entry x y z s) (scalar x y z) := by
  have expansion : scalar x y z = (
    let a0 := mask (mask (addImm (mask y) 0))
    a0) := by
    simp only [scalar, mask_mask, move]
  rw [expansion]
  apply spec_of_observe (n := 2)
  rw [correspondence]
  unfold lifted
  let s0 := enter image.entry x y z s
  let s1 : State := next (write s0 10 (addImm (mask y) 0))
  rw [advance 0x80010000 0 s1 rfl rfl (by decide) (by rfl) (by rfl)]
  let s2 : State := {s1 with pc := 0}
  rw [advance 0x80010004 1 s2 rfl rfl (by decide) (by rfl) (by exact ret_zero s1 rfl)]
  rfl

end Cert_latter_rv32im

#print axioms Cert_latter_rv32im.correspondence
#print axioms Cert_latter_rv32im.scalar_correct

open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt

namespace Cert_latter_rv32im
def source (x y z : WordR) : Nat := (if (y.val = 1) then 1 else 0)
theorem inhabited : ∃ x y z : WordR, (x.val < 2) ∧ (y.val < 2) ∧ ((x.val = 1) ↔ True) := by
  exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, by decide +kernel⟩
#print axioms inhabited
theorem application (x y z : WordR) (s : State) (h0 : (x.val < 2)) (h1 : (y.val < 2)) (h2 : ((x.val = 1) ↔ True)) :
    Correct image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
theorem satisfies (x y z : WordR) (s : State) (h0 : (x.val < 2)) (h1 : (y.val < 2)) (h2 : ((x.val = 1) ↔ True)) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ (((v = 1) ↔ (y.val = 1))) := by
  refine ⟨source x y z, application x y z s h0 h1 h2, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
end Cert_latter_rv32im


namespace Cert_latter_rv32im
def latter_domain_tree : Formula := (pEqB (bRef 1) bYes)
def latter_domain (arg0 : Bool) (arg1 : Bool) : Prop := accept (fun index => 0) (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (false))) latter_domain_tree = true
theorem latter_domain_reflects (arg0 : Bool) (arg1 : Bool) :
    latter_domain arg0 arg1 ↔ holds (fun index => 0) (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (false))) latter_domain_tree :=
  reflects _ _ _
def latter_domain_model (m : ScalarModel) (arg0 : Bool) (arg1 : Bool) : Prop :=
  m.run (fun index => 0) (fun index => cond (index == 1) (arg0) (cond (index == 2) (arg1) (false))) latter_domain_tree = m.bit true
theorem latter_domain_transport (m : ScalarModel) (arg0 : Bool) (arg1 : Bool) :
    latter_domain_model m arg0 arg1 ↔ latter_domain arg0 arg1 :=
  m.transport _ _ _
#print axioms latter_domain_transport
#print axioms latter_domain_reflects

def latter_relation_tree : Formula := (pEqB (bRef 0) (bRef 2))
def latter_relation (result : Bool) (arg0 : Bool) (arg1 : Bool) : Prop := accept (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (false)))) latter_relation_tree = true
theorem latter_relation_reflects (result : Bool) (arg0 : Bool) (arg1 : Bool) :
    latter_relation result arg0 arg1 ↔ holds (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (false)))) latter_relation_tree :=
  reflects _ _ _
def latter_relation_model (m : ScalarModel) (result : Bool) (arg0 : Bool) (arg1 : Bool) : Prop :=
  m.run (fun index => 0) (fun index => cond (index == 0) (result) (cond (index == 1) (arg0) (cond (index == 2) (arg1) (false)))) latter_relation_tree = m.bit true
theorem latter_relation_transport (m : ScalarModel) (result : Bool) (arg0 : Bool) (arg1 : Bool) :
    latter_relation_model m result arg0 arg1 ↔ latter_relation result arg0 arg1 :=
  m.transport _ _ _
#print axioms latter_relation_transport
#print axioms latter_relation_reflects

def inputDomain (x y z : WordR) : Prop := (x.val < 2) ∧ (y.val < 2) ∧ (latter_domain (decide (x.val = 1)) (decide (y.val = 1)))
def outputRelation (x y z : WordR) (v : Nat) : Prop := latter_relation (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1))

theorem domainEquivalent (x y z : WordR) :
    inputDomain x y z ↔ (((x.val < 2)) ∧ ((y.val < 2)) ∧ (((x.val = 1) ↔ True))) := by
  simp [inputDomain, latter_domain, latter_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent (x y z : WordR) (v : Nat) (hv : v < 2) :
    outputRelation x y z v ↔ (((v = 1) ↔ (y.val = 1))) := by
  unfold outputRelation
  rw [latter_relation_reflects]
  simp [holds, number, flagValue, Portable.not, eqb, latter_relation_tree]
  all_goals by_cases hx : x.val = 1 <;> by_cases hy : y.val = 1 <;> simp_all
  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
  obtain ⟨h0, h1, h2⟩ := legacyPre
  have hpost : ∀ v, v = source x y z → (((v = 1) ↔ (y.val = 1))) := by
    intro v h
    subst v
    unfold source
    first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
  have eqPost := hpost _ rfl
  have bounded : source x y z < 2 := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s h0 h1 h2, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) (x y z : WordR) :
    ((x.val < 2) ∧ (y.val < 2) ∧ (latter_domain_model m (decide (x.val = 1)) (decide (y.val = 1)))) ↔ (((x.val < 2)) ∧ ((y.val < 2)) ∧ (((x.val = 1) ↔ True))) := by
  rw [latter_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) (x y z : WordR) (v : Nat) (hv : v < 2) :
    latter_relation_model m (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1)) ↔ (((v = 1) ↔ (y.val = 1))) := by
  rw [latter_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (y.val < 2) ∧ (latter_domain_model m (decide (x.val = 1)) (decide (y.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ latter_relation_model m (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1)) := by
  rw [latter_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [latter_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) (x y z : WordR) :
    ((x.val < 2) ∧ (y.val < 2) ∧ (latter_domain_model r.scalar (decide (x.val = 1)) (decide (y.val = 1)))) ↔ (((x.val < 2)) ∧ ((y.val < 2)) ∧ (((x.val = 1) ↔ True))) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) (x y z : WordR) (v : Nat) (hv : v < 2) :
    latter_relation_model r.scalar (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1)) ↔ (((v = 1) ↔ (y.val = 1))) := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) (x y z : WordR) (s : State) (input : (x.val < 2) ∧ (y.val < 2) ∧ (latter_domain_model r.scalar (decide (x.val = 1)) (decide (y.val = 1)))) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ v < 2 ∧ latter_relation_model r.scalar (decide (v = 1)) (decide (x.val = 1)) (decide (y.val = 1)) := modelCorrect r.scalar x y z s input

theorem observedMode (x y z : WordR) (s : State) (input : inputDomain x y z) :
    ∃ v, Correct image (enter image.entry x.val y.val z.val s) v ∧ outcome .totalRun True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .totalRun _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end Cert_latter_rv32im

end Archive_Cert_latter_rv32im