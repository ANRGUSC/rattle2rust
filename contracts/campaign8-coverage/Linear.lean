import Lean
import Std.Tactic.BVDecide

/-! `bv_linear`: put sums with constant coefficients into one normal form.
`(x <<< 3) - x` and `x * 7` then become the same term, which the bit-blaster
shares instead of comparing two adder trees. Checked by reflection. -/
namespace BVK
open Lean Meta Elab Tactic

initialize registerTraceClass `bv_linear

inductive Lin where
  | atom (i : Nat)
  | lit (n : Nat)
  | add (a b : Lin)
  | sub (a b : Lin)
  | neg (a : Lin)
  | not (a : Lin)
  | mul (a : Lin) (n : Nat)
  | lmul (n : Nat) (a : Lin)
  | shl (a : Lin) (k : Nat)
  | shlN (a : Lin) (k : Nat)
  deriving BEq

namespace Lin
def den {w} (at' : List (BitVec w)) : Lin → BitVec w
  | atom i => at'.getD i 0#w
  | lit n => BitVec.ofNat w n
  | add a b => den at' a + den at' b
  | sub a b => den at' a - den at' b
  | neg a => -den at' a
  | not a => ~~~den at' a
  | mul a n => den at' a * BitVec.ofNat w n
  | lmul n a => BitVec.ofNat w n * den at' a
  | shl a k => den at' a <<< BitVec.ofNat w k
  | shlN a k => den at' a <<< k

/-- Coefficients: constant first, then one per atom. -/
def addP (m : Nat) : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => ((a + b) % m) :: addP m p q
def scale (m n : Nat) : List Nat → List Nat
  | [] => []
  | a :: p => (a * n % m) :: scale m n p
def unit : Nat → List Nat
  | 0 => [1]
  | i+1 => 0 :: unit i
def norm (w : Nat) : Lin → List Nat
  | atom i => 0 :: unit i
  | lit n => [n % 2^w]
  | add a b => addP (2^w) (norm w a) (norm w b)
  | sub a b => addP (2^w) (norm w a) (scale (2^w) (2^w - 1) (norm w b))
  | neg a => scale (2^w) (2^w - 1) (norm w a)
  | not a => addP (2^w) (scale (2^w) (2^w - 1) (norm w a)) [2^w - 1]
  | mul a n | lmul n a => scale (2^w) n (norm w a)
  | shl a k => scale (2^w) (2^(k % 2^w)) (norm w a)
  | shlN a k => scale (2^w) (2^k) (norm w a)
/-- Equality of coefficient lists up to trailing zeros. -/
def same : List Nat → List Nat → Bool
  | [], q => q.all (· == 0)
  | p, [] => p.all (· == 0)
  | a :: p, b :: q => a == b && same p q

def denP {w} : List (BitVec w) → List Nat → BitVec w
  | x :: xs, a :: p => BitVec.ofNat w a * x + denP xs p
  | _, _ => 0#w

theorem ofNat_mod' (w a : Nat) : BitVec.ofNat w (a % 2^w) = BitVec.ofNat w a := by
  apply BitVec.eq_of_toNat_eq; simp
theorem ofNat_mul' (w a b : Nat) : BitVec.ofNat w (a * b) = BitVec.ofNat w a * BitVec.ofNat w b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]
theorem ofNat_add' (w a b : Nat) : BitVec.ofNat w (a + b) = BitVec.ofNat w a + BitVec.ofNat w b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem denP_add {w} (xs : List (BitVec w)) (p q) : denP xs (addP (2^w) p q) = denP xs p + denP xs q := by
  induction xs generalizing p q with
  | nil => cases p <;> cases q <;> simp [denP]
  | cons x xs ih =>
    cases p with
    | nil => simp [addP, denP]
    | cons a p => cases q with
      | nil => simp [addP, denP]
      | cons b q =>
        simp only [addP, denP, ih, ofNat_mod', ofNat_add', BitVec.add_mul]
        ac_rfl
theorem denP_scale {w} (xs : List (BitVec w)) (n p) :
    denP xs (scale (2^w) n p) = denP xs p * BitVec.ofNat w n := by
  induction xs generalizing p with
  | nil => cases p <;> simp [denP]
  | cons x xs ih =>
    cases p with
    | nil => simp [scale, denP]
    | cons a p =>
      simp only [scale, denP, ih, ofNat_mod', ofNat_mul', BitVec.add_mul]
      congr 1; ac_rfl
theorem denP_unit {w} (xs : List (BitVec w)) (i) : denP xs (unit i) = xs.getD i 0#w := by
  induction xs generalizing i with
  | nil => simp [denP]
  | cons x xs ih => cases i with
    | zero => cases xs <;> simp [unit, denP]
    | succ i => simp [unit, denP, ih]
theorem mul_neg_one {w} (x : BitVec w) : x * BitVec.ofNat w (2^w - 1) = -x := by
  have : BitVec.ofNat w (2^w - 1) = -1#w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · exact Subsingleton.elim _ _
    · apply BitVec.eq_of_toNat_eq
      have : 2 ≤ 2 ^ w := by calc 2 = 2^1 := rfl
                                  _ ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
      rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2^w)]
  rw [this, BitVec.mul_neg, BitVec.mul_one]

theorem norm_sound {w} (xs : List (BitVec w)) (e : Lin) : denP (1#w :: xs) (norm w e) = den xs e := by
  induction e with
  | atom i => simp [norm, denP, den, denP_unit]
  | lit n => cases xs <;> simp [norm, denP, den, ofNat_mod']
  | add a b iha ihb => simp only [norm, denP_add, den, iha, ihb]
  | sub a b iha ihb => simp only [norm, denP_add, denP_scale, den, iha, ihb, mul_neg_one, BitVec.sub_eq_add_neg]
  | neg a ih => simp only [norm, denP_scale, den, ih, mul_neg_one]
  | not a ih =>
    have h : denP (1#w :: xs) [2^w - 1] = -1#w := by
      have := mul_neg_one (1#w)
      rw [BitVec.one_mul] at this
      cases xs <;> simp [denP, this]
    simp only [norm, denP_add, denP_scale, den, ih, mul_neg_one, h]
    rw [BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg]
  | mul a n ih => simp only [norm, denP_scale, den, ih]
  | lmul n a ih => simp only [norm, denP_scale, den, ih]; exact BitVec.mul_comm ..
  | shl a k ih =>
    simp only [norm, denP_scale, den, ih]
    apply BitVec.eq_of_toNat_eq
    show _ = (den xs a <<< (BitVec.ofNat w k).toNat).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp
  | shlN a k ih =>
    simp only [norm, denP_scale, den, ih]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    simp

theorem denP_zero {w} (xs : List (BitVec w)) (p : List Nat) (h : p.all (· == 0) = true) : denP xs p = 0#w := by
  induction xs generalizing p with
  | nil => cases p <;> rfl
  | cons x xs ih => cases p with
    | nil => rfl
    | cons a p =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp [denP, h.1, ih p h.2]
theorem same_sound {w} (xs : List (BitVec w)) (p q) (h : same p q = true) : denP xs p = denP xs q := by
  induction xs generalizing p q with
  | nil => cases p <;> cases q <;> rfl
  | cons x xs ih =>
    cases p with
    | nil => rw [denP_zero _ q (by cases q <;> first | rfl | simpa [same] using h)]; rfl
    | cons a p => cases q with
      | nil => rw [denP_zero _ (a :: p) (by simpa [same] using h)]; rfl
      | cons b q =>
        simp only [same, Bool.and_eq_true, beq_iff_eq] at h
        simp only [denP, h.1, ih p q h.2]
theorem eq_of_norm {w} (xs : List (BitVec w)) (a b : Lin) (h : same (norm w a) (norm w b) = true) :
    den xs a = den xs b := by
  rw [← norm_sound, ← norm_sound]; exact same_sound _ _ _ h

/-! ### Reification -/
def toE : Lin → Expr
  | atom i => mkApp (mkConst ``atom) (mkRawNatLit i)
  | lit n => mkApp (mkConst ``lit) (mkRawNatLit n)
  | add a b => mkApp2 (mkConst ``add) a.toE b.toE
  | sub a b => mkApp2 (mkConst ``sub) a.toE b.toE
  | neg a => mkApp (mkConst ``neg) a.toE
  | not a => mkApp (mkConst ``not) a.toE
  | mul a n => mkApp2 (mkConst ``mul) a.toE (mkRawNatLit n)
  | lmul n a => mkApp2 (mkConst ``lmul) (mkRawNatLit n) a.toE
  | shl a k => mkApp2 (mkConst ``shl) a.toE (mkRawNatLit k)
  | shlN a k => mkApp2 (mkConst ``shlN) a.toE (mkRawNatLit k)

private def litOf (w : Nat) (e : Expr) : MetaM (Option Nat) := do
  let some ⟨w', n⟩ ← getBitVecValue? e | return none
  return if w' == w then some n.toNat else none

partial def reify (w : Nat) (e : Expr) : StateT (Array Expr) MetaM Lin := do
  if let some n ← litOf w e then return lit n
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => return add (← reify w a) (← reify w b)
  | HSub.hSub _ _ _ _ a b => return sub (← reify w a) (← reify w b)
  | Neg.neg _ _ a => return neg (← reify w a)
  | Complement.complement _ _ a => return not (← reify w a)
  | HMul.hMul _ _ _ _ a b =>
    if let some n ← litOf w b then return mul (← reify w a) n
    if let some n ← litOf w a then return lmul n (← reify w b)
    leaf e
  | HShiftLeft.hShiftLeft _ _ _ _ a k =>
    if let some n ← litOf w k then return shl (← reify w a) n
    if let some n := k.nat? then if n < w then return shlN (← reify w a) n
    leaf e
  | _ => leaf e
where
  leaf (e : Expr) : StateT (Array Expr) MetaM Lin := do
    let xs ← get
    if let some i := xs.findIdx? (· == e) then return atom i
    set (xs.push e); return atom xs.size

/-- Canonical expression: positive terms, then negative ones, then the constant. -/
def canon (w : Nat) (atoms : Array Expr) (p : List Nat) : Lin := Id.run do
  let m := 2^w
  let coef (i : Nat) := p.getD i 0
  let order := (Array.range atoms.size).qsort fun i j => atoms[i]!.quickLt atoms[j]!
  let term (c i : Nat) : Lin := if c == 1 then atom i else mul (atom i) c
  let mut acc : Option Lin := none
  for i in order do
    let c := coef (i+1)
    if c != 0 && 2 * c ≤ m then acc := some (match acc with | none => term c i | some a => add a (term c i))
  for i in order do
    let c := coef (i+1)
    if 2 * c > m then
      acc := some (match acc with | none => neg (term (m-c) i) | some a => sub a (term (m-c) i))
  let k := coef 0
  match acc with
  | none => return lit k
  | some a => return if k == 0 then a else add a (lit k)

def toBV (w : Nat) (atoms : Array Expr) : Lin → MetaM Expr
  | atom i => return atoms[i]!
  | lit n => return toExpr (BitVec.ofNat w n)
  | add a b => do mkAppM ``HAdd.hAdd #[← toBV w atoms a, ← toBV w atoms b]
  | sub a b => do mkAppM ``HSub.hSub #[← toBV w atoms a, ← toBV w atoms b]
  | neg a => do mkAppM ``Neg.neg #[← toBV w atoms a]
  | not a => do mkAppM ``Complement.complement #[← toBV w atoms a]
  | mul a n => do mkAppM ``HMul.hMul #[← toBV w atoms a, toExpr (BitVec.ofNat w n)]
  | lmul n a => do mkAppM ``HMul.hMul #[toExpr (BitVec.ofNat w n), ← toBV w atoms a]
  | shl a k => do mkAppM ``HShiftLeft.hShiftLeft #[← toBV w atoms a, toExpr (BitVec.ofNat w k)]
  | shlN a k => do mkAppM ``HShiftLeft.hShiftLeft #[← toBV w atoms a, mkNatLit k]

def run (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnfR (← inferType e)
  let_expr BitVec wE := ty | return none
  let some w ← getNatValue? wE | return none
  let (l, atoms) ← (reify w e).run #[]
  let c := canon w atoms (norm w l)
  if c == l then return none
  let new ← toBV w atoms c
  if new == e then return none
  let bv := mkApp (mkConst ``BitVec) wE
  let le := l.toE; let ce := c.toE
  let tt := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool)
    (mkApp2 (mkConst ``same) (mkApp2 (mkConst ``norm) wE le) (mkApp2 (mkConst ``norm) wE ce))
  trace[bv_linear] "{e}\n==> {new}"
  -- check the identity over variables, then instantiate: comparing the atoms
  -- themselves could make the kernel unfold their arithmetic
  let decls := atoms.map fun _ => (`x, BinderInfo.default, fun _ => pure bv)
  let gen ← withLocalDecls decls fun xs => do
    let abs (t : Expr) := t.replace fun s => (atoms.findIdx? (· == s)).map (xs[·]!)
    let list := xs.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) bv a r) (mkApp (mkConst ``List.nil [0]) bv)
    let h := mkAppN (mkConst ``eq_of_norm) #[wE, list, le, ce, tt]
    mkLambdaFVars xs (← mkExpectedTypeHint h (← mkEq (abs e) (abs new)))
  return some (new, mkAppN gen atoms)
end Lin

private def linProc : Simp.Simproc := fun e => do
  let some (new, h) ← Lin.run e | return .continue
  return .done { expr := new, proof? := some h }

simproc_decl linAdd ((_ : BitVec _) + (_ : BitVec _)) := linProc
simproc_decl linSub ((_ : BitVec _) - (_ : BitVec _)) := linProc
simproc_decl linNeg (-(_ : BitVec _)) := linProc
simproc_decl linMul ((_ : BitVec _) * (_ : BitVec _)) := linProc
simproc_decl linShl ((_ : BitVec _) <<< (_ : BitVec _)) := linProc
simproc_decl linShlNat ((_ : BitVec _) <<< (_ : Nat)) := linProc

/-- Normalize constant-coefficient sums everywhere in the goal. -/
macro "bv_linear" : tactic => `(tactic| try simp only [BVK.linAdd, BVK.linSub, BVK.linNeg, BVK.linMul,
  BVK.linShl, BVK.linShlNat])
end BVK
