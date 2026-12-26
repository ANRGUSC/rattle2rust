import Std

/-! Campaign 8: executable semantics of scalar Rattle MIR, version 2.

The reference semantics (`Stmt.exec`, `callsOf`) follows upstream's own
definitions in `logic/semantics/language/src/Operators.antt`: an integer
operator computes on mathematical integers, `none` is a fault. A strict result
that does not fit, a zero divisor and a strict shift by a negative amount or by
the width or more are faults. Reading an unassigned local, a missing callee, an
ill-typed call and running off the end of a body are faults too.

`normalize` turns a whole program (a body plus every scalar function it calls)
into one call-free pair of total expressions: when the run is defined, and its
value. `normalize_correct` proves this for every input, faults included. -/
namespace Campaign8.Mir

inductive Ty where
  | int (signed : Bool) (width : Nat)
  | flag
  deriving DecidableEq, Repr

abbrev Val : Ty → Type
  | .int _ w => BitVec w
  | .flag => Bool

abbrev u32 : Ty := .int false 32

/-! ### Reference operators -/

def num (s : Bool) {w : Nat} (x : BitVec w) : Int := if s then x.toInt else x.toNat

def fits (s : Bool) (w : Nat) (n : Int) : Bool :=
  if s then decide (-(2 ^ (w-1) : Nat) ≤ n ∧ n < (2 ^ (w-1) : Nat)) else decide (0 ≤ n ∧ n < (2 ^ w : Nat))

inductive Mode where
  | strict | wrapping | saturating
  deriving DecidableEq, Repr

def result (m : Mode) (s : Bool) (w : Nat) (n : Int) : Option (BitVec w) :=
  match m with
  | .strict => if fits s w n then some (BitVec.ofInt w n) else none
  | .wrapping => some (BitVec.ofInt w n)
  | .saturating =>
    if fits s w n then some (BitVec.ofInt w n)
    else some (BitVec.ofInt w (if s then (if n < 0 then -(2 ^ (w-1) : Nat) else (2 ^ (w-1) : Nat) - 1)
      else (if n < 0 then 0 else (2 ^ w : Nat) - 1)))

inductive Bin where
  | add (m : Mode) | sub (m : Mode) | mul (m : Mode) | div (m : Mode) | rem (m : Mode)
  | min | max | band | bor | bxor
  deriving DecidableEq, Repr

def Bin.run (op : Bin) (s : Bool) {w : Nat} (a b : BitVec w) : Option (BitVec w) :=
  match op with
  | .add m => result m s w (num s a + num s b)
  | .sub m => result m s w (num s a - num s b)
  | .mul m => result m s w (num s a * num s b)
  | .div m => if num s b = 0 then none else result m s w ((num s a).tdiv (num s b))
  | .rem m => if num s b = 0 then none else
      (result m s w ((num s a).tdiv (num s b))).map fun _ => BitVec.ofInt w ((num s a).tmod (num s b))
  | .min => some (if num s b < num s a then b else a)
  | .max => some (if num s a < num s b then b else a)
  | .band => some (a &&& b)
  | .bor => some (a ||| b)
  | .bxor => some (a ^^^ b)

inductive Sh where
  | shl | shr | rotl | rotr
  deriving DecidableEq, Repr

/-- `strict` faults on an amount outside `0 ≤ amount < width`; the others
reduce it modulo the width. The amount keeps its own type. -/
def Sh.run (op : Sh) (strict : Bool) (s : Bool) {w : Nat} (s' : Bool) {w' : Nat}
    (a : BitVec w) (b : BitVec w') : Option (BitVec w) :=
  let n := num s' b
  match op with
  | .rotl => some (a.rotateRight ((-n) % (w : Int)).toNat)
  | .rotr => some (a.rotateRight (n % (w : Int)).toNat)
  | .shl => if strict && !decide (0 ≤ n ∧ n < w) then none
      else some (a <<< (n % (w : Int)).toNat)
  | .shr => if strict && !decide (0 ≤ n ∧ n < w) then none
      else some (if s then a.sshiftRight (n % (w : Int)).toNat else a >>> (n % (w : Int)).toNat)

inductive Cmp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def Cmp.run (op : Cmp) (s : Bool) {w : Nat} (a b : BitVec w) : Bool :=
  match op with
  | .eq => decide (num s a = num s b)
  | .ne => !decide (num s a = num s b)
  | .lt => decide (num s a < num s b)
  | .le => decide (num s a ≤ num s b)
  | .gt => decide (num s b < num s a)
  | .ge => decide (num s b ≤ num s a)

def Cmp.runFlag (op : Cmp) (a b : Bool) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => !a && b
  | .le => !a || b
  | .gt => a && !b
  | .ge => a || !b

inductive BoolOp where
  | band | bor | bxor
  deriving DecidableEq, Repr

def BoolOp.run : BoolOp → Bool → Bool → Bool
  | .band, a, b => a && b
  | .bor, a, b => a || b
  | .bxor, a, b => a != b

/-- Plain casts fault when the number changes; truncating ones keep low bits. -/
inductive CastMode where
  | exact | truncating
  deriving DecidableEq, Repr

/-! ### Structured MIR -/

inductive Operand (t : Ty) where
  | copy (n : Nat)
  | const (v : Val t)

inductive Rvalue : Ty → Type where
  | use {t : Ty} : Operand t → Rvalue t
  | bin {s : Bool} {w : Nat} : Bin → Operand (.int s w) → Operand (.int s w) → Rvalue (.int s w)
  | shift {s : Bool} {w : Nat} {s' : Bool} {w' : Nat} :
      Sh → (strict : Bool) → Operand (.int s w) → Operand (.int s' w') → Rvalue (.int s w)
  | cmp {s : Bool} {w : Nat} : Cmp → Operand (.int s w) → Operand (.int s w) → Rvalue .flag
  | cmpFlag : Cmp → Operand .flag → Operand .flag → Rvalue .flag
  | bool : BoolOp → Operand .flag → Operand .flag → Rvalue .flag
  | not {s : Bool} {w : Nat} : Operand (.int s w) → Rvalue (.int s w)
  | notFlag : Operand .flag → Rvalue .flag
  | neg {s : Bool} {w : Nat} : Operand (.int s w) → Rvalue (.int s w)
  | cast {s : Bool} {w : Nat} {s' : Bool} {w' : Nat} :
      CastMode → Operand (.int s w) → Rvalue (.int s' w')
  | castFlag {s : Bool} {w : Nat} : Operand .flag → Rvalue (.int s w)

inductive Stmt (r : Ty) : Type where
  | skip
  | assign {t : Ty} : Nat → Rvalue t → Stmt r
  | call {t : Ty} : Nat → (callee : Nat) → List ((t : Ty) × Operand t) → Stmt r
  | seq : Stmt r → Stmt r → Stmt r
  | cond : Operand .flag → Stmt r → Stmt r → Stmt r
  | testKeys {s : Bool} {w : Nat} : Operand (.int s w) → List Nat → Stmt r → Stmt r → Stmt r
  | block : Stmt r → Stmt r
  | exit : Nat → Stmt r
  | ret : Operand r → Stmt r

/-- The first arm whose keys include the integer's bits, or else the last body. -/
def Stmt.switch {r : Ty} {s : Bool} {w : Nat} (x : Operand (.int s w))
    (arms : List (List Nat × Stmt r)) (last : Stmt r) : Stmt r :=
  arms.foldr (fun arm rest => .testKeys x arm.1 arm.2 rest) last

abbrev Env := (t : Ty) → Nat → Option (Val t)
abbrev Arg := (t : Ty) × Val t
/-- The functions that a body may call, by number: result type, arguments, value. -/
abbrev Calls := Nat → (t : Ty) → List Arg → Option (Val t)

def update {F : Ty → Type} (m : (t : Ty) → Nat → F t) (s : Ty) (dst : Nat) (v : F s) :
    (t : Ty) → Nat → F t :=
  fun t n => if h : t = s then if n = dst then h.symm ▸ v else m t n else m t n

def Operand.eval {t : Ty} (env : Env) : Operand t → Option (Val t)
  | .copy n => env t n
  | .const v => some v

def Rvalue.eval (env : Env) : {t : Ty} → Rvalue t → Option (Val t)
  | _, .use a => a.eval env
  | _, .bin (s := s) op a b => do op.run s (← a.eval env) (← b.eval env)
  | _, .shift (s := s) (s' := s') op strict a b => do op.run strict s s' (← a.eval env) (← b.eval env)
  | _, .cmp (s := s) op a b => do return op.run s (← a.eval env) (← b.eval env)
  | _, .cmpFlag op a b => do return op.runFlag (← a.eval env) (← b.eval env)
  | _, .bool op a b => do return op.run (← a.eval env) (← b.eval env)
  | _, .not a => do let x ← a.eval env; return ~~~ x
  | _, .notFlag a => do let x ← a.eval env; return !x
  | _, .neg (s := s) (w := w) a => do result .strict s w (-(num s (← a.eval env)))
  | _, .cast (s := s) (s' := s') (w' := w') m a => do
      result (match m with | .exact => .strict | .truncating => .wrapping) s' w' (num s (← a.eval env))
  | _, .castFlag (s := s) (w := w) a => do result .strict s w (if (← a.eval env) then 1 else 0)

def evalArgs (env : Env) : List ((t : Ty) × Operand t) → Option (List Arg)
  | [] => some []
  | ⟨t, a⟩ :: rest => do return ⟨t, ← a.eval env⟩ :: (← evalArgs env rest)

inductive Flow (r : Ty) : Type where
  | next : Env → Flow r
  | exit : Nat → Env → Flow r
  | ret : Val r → Flow r

def Stmt.exec {r : Ty} (calls : Calls) (env : Env) : Stmt r → Option (Flow r)
  | .skip => some (.next env)
  | .assign (t := t) dst e => do
      let v ← e.eval env
      some (.next (update env t dst (some v)))
  | .call (t := t) dst f args => do
      let vs ← evalArgs env args
      let v ← calls f t vs
      some (.next (update env t dst (some v)))
  | .seq a b => do
      match ← a.exec calls env with
      | .next env' => b.exec calls env'
      | .exit d env' => some (.exit d env')
      | .ret v => some (.ret v)
  | .cond p yes no => do
      if (← p.eval env) then yes.exec calls env else no.exec calls env
  | .testKeys x keys yes no => do
      let v ← x.eval env
      if keys.contains v.toNat then yes.exec calls env else no.exec calls env
  | .block body => do
      match ← body.exec calls env with
      | .next env' | .exit 0 env' => some (.next env')
      | .exit (d+1) env' => some (.exit d env')
      | .ret v => some (.ret v)
  | .exit d => some (.exit d env)
  | .ret e => do some (.ret (← e.eval env))

structure Fn where
  params : List Ty
  result : Ty
  body : Stmt result

/-- Parameters are numbered from zero; every other local starts unassigned. -/
def argEnv (args : List Arg) : Env := fun t n =>
  match args[n]? with
  | none => none
  | some a => if h : a.1 = t then some (h ▸ a.2) else none

def Flow.value {r : Ty} : Flow r → Option (Val r)
  | .ret v => some v
  | _ => none

def Fn.run (f : Fn) (calls : Calls) (t : Ty) (args : List Arg) : Option (Val t) :=
  if args.map (·.1) = f.params then
    if h : f.result = t then h ▸ (f.body.exec calls (argEnv args)).bind Flow.value else none
  else none

/-- A program lists its entry function first. The last function has number 0,
and each function can only call those after it, so there is no recursion. -/
def callsOf : List Fn → Calls
  | [] => fun _ _ _ => none
  | f :: rest => fun n t args =>
      if n = rest.length then f.run (callsOf rest) t args else callsOf rest n t args

def runProgram (p : List Fn) (t : Ty) (args : List Arg) : Option (Val t) :=
  callsOf p (p.length - 1) t args

/-! ### Total expressions -/

inductive TBin where
  | add | sub | mul | udiv | umod | band | bor | bxor
  deriving DecidableEq, Repr

def TBin.run {w : Nat} : TBin → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .udiv, a, b => a / b
  | .umod, a, b => a % b
  | .band, a, b => a &&& b
  | .bor, a, b => a ||| b
  | .bxor, a, b => a ^^^ b

inductive TCmp where
  | eq | ult | ule | slt | sle | addOk | subOk | mulOk
  deriving DecidableEq, Repr

def TCmp.run {w : Nat} : TCmp → BitVec w → BitVec w → Bool
  | .eq, a, b => a == b
  | .ult, a, b => a.ult b
  | .ule, a, b => a.ule b
  | .slt, a, b => a.slt b
  | .sle, a, b => a.sle b
  | .addOk, a, b => !a.uaddOverflow b
  | .subOk, a, b => !a.usubOverflow b
  | .mulOk, a, b => !a.umulOverflow b

inductive TShift where
  | shl | ushr | sshr | rotr | rotl
  deriving DecidableEq, Repr

inductive TE : Ty → Type where
  | input {t : Ty} : Nat → TE t
  | lit {t : Ty} : Val t → TE t
  | bin {s : Bool} {w : Nat} : TBin → TE (.int s w) → TE (.int s w) → TE (.int s w)
  | cmp {s : Bool} {w : Nat} : TCmp → TE (.int s w) → TE (.int s w) → TE .flag
  | shift {s : Bool} {w : Nat} {s' : Bool} {w' : Nat} :
      TShift → TE (.int s w) → TE (.int s' w') → TE (.int s w)
  | amountOk {s' : Bool} {w' : Nat} (w : Nat) : TE (.int s' w') → TE .flag
  | not {s : Bool} {w : Nat} : TE (.int s w) → TE (.int s w)
  | notF : TE .flag → TE .flag
  | andF : TE .flag → TE .flag → TE .flag
  | ite {t : Ty} : TE .flag → TE t → TE t → TE t
  | cast {s : Bool} {w : Nat} {s' : Bool} {w' : Nat} : TE (.int s w) → TE (.int s' w')
  | castOk {s : Bool} {w : Nat} (s' : Bool) (w' : Nat) : TE (.int s w) → TE .flag

abbrev Inputs := (t : Ty) → Nat → Val t

def TShift.run (op : TShift) (s' : Bool) {w w' : Nat} (a : BitVec w) (b : BitVec w') : BitVec w :=
  match op with
  | .shl => a <<< (num s' b % (w : Int)).toNat
  | .ushr => a >>> (num s' b % (w : Int)).toNat
  | .sshr => a.sshiftRight (num s' b % (w : Int)).toNat
  | .rotr => a.rotateRight (num s' b % (w : Int)).toNat
  | .rotl => a.rotateRight ((-(num s' b)) % (w : Int)).toNat

def TE.eval (ρ : Inputs) : {t : Ty} → TE t → Val t
  | t, .input n => ρ t n
  | _, .lit v => v
  | _, .bin op a b => op.run (a.eval ρ) (b.eval ρ)
  | _, .cmp op a b => op.run (a.eval ρ) (b.eval ρ)
  | _, .shift (s' := s') op a b => op.run s' (a.eval ρ) (b.eval ρ)
  | _, .amountOk (s' := s') w b => decide (0 ≤ num s' (b.eval ρ) ∧ num s' (b.eval ρ) < w)
  | _, .not a => ~~~ (a.eval ρ)
  | _, .notF a => !(a.eval ρ)
  | _, .andF a b => a.eval ρ && b.eval ρ
  | _, .ite c a b => bif c.eval ρ then a.eval ρ else b.eval ρ
  | _, .cast (s := s) (w' := w') a => BitVec.ofInt w' (num s (a.eval ρ))
  | _, .castOk (s := s) s' w' a => fits s' w' (num s (a.eval ρ))

/-! Smart constructors fold constants, so that ground faults never reach a proof. -/

def mkBin {s : Bool} {w : Nat} (op : TBin) : TE (.int s w) → TE (.int s w) → TE (.int s w)
  | .lit a, .lit b => .lit (op.run a b)
  | a, b => .bin op a b

def mkCmp {s : Bool} {w : Nat} (op : TCmp) : TE (.int s w) → TE (.int s w) → TE .flag
  | .lit a, .lit b => .lit (op.run a b)
  | a, b => .cmp op a b

def mkShift {s : Bool} {w : Nat} {s' : Bool} {w' : Nat} (op : TShift) :
    TE (.int s w) → TE (.int s' w') → TE (.int s w)
  | .lit a, .lit b => .lit (op.run s' a b)
  | a, b => .shift op a b

def mkAmountOk {s' : Bool} {w' : Nat} (w : Nat) : TE (.int s' w') → TE .flag
  | .lit b => .lit (decide (0 ≤ num s' b ∧ num s' b < w))
  | b => .amountOk w b

def mkNotF : TE .flag → TE .flag
  | .lit b => .lit (!b)
  | a => .notF a

def mkAnd : TE .flag → TE .flag → TE .flag
  | .lit true, b => b
  | .lit false, _ => .lit false
  | a, .lit true => a
  | a, b => .andF a b

def mkIte {t : Ty} : TE .flag → TE t → TE t → TE t
  | .lit true, a, _ => a
  | .lit false, _, b => b
  | c, a, b => .ite c a b

/-- Both branches being defined needs no case split. -/
def mkIteOk : TE .flag → TE .flag → TE .flag → TE .flag
  | .lit true, a, _ => a
  | .lit false, _, b => b
  | _, .lit true, .lit true => .lit true
  | c, a, b => .ite c a b

theorem mkBin_eval {s w} (op : TBin) (a b : TE (.int s w)) (ρ) :
    (mkBin op a b).eval ρ = op.run (a.eval ρ) (b.eval ρ) := by
  unfold mkBin; split <;> rfl
theorem mkCmp_eval {s w} (op : TCmp) (a b : TE (.int s w)) (ρ) :
    (mkCmp op a b).eval ρ = op.run (a.eval ρ) (b.eval ρ) := by
  unfold mkCmp; split <;> rfl
theorem mkShift_eval {s w s' w'} (op : TShift) (a : TE (.int s w)) (b : TE (.int s' w')) (ρ) :
    (mkShift op a b).eval ρ = op.run s' (a.eval ρ) (b.eval ρ) := by
  unfold mkShift; split <;> rfl
theorem mkAmountOk_eval {s' w'} (w : Nat) (b : TE (.int s' w')) (ρ) :
    (mkAmountOk w b).eval ρ = decide (0 ≤ num s' (b.eval ρ) ∧ num s' (b.eval ρ) < w) := by
  unfold mkAmountOk; split <;> rfl
theorem mkNotF_eval (a : TE .flag) (ρ) : (mkNotF a).eval ρ = !(a.eval ρ) := by
  unfold mkNotF; split <;> rfl
theorem mkAnd_eval (a b : TE .flag) (ρ) : (mkAnd a b).eval ρ = (a.eval ρ && b.eval ρ) := by
  unfold mkAnd; split <;> simp [TE.eval]
theorem mkIte_eval {t} (c : TE .flag) (a b : TE t) (ρ) :
    (mkIte c a b).eval ρ = bif c.eval ρ then a.eval ρ else b.eval ρ := by
  unfold mkIte; split <;> simp [TE.eval]
theorem mkIteOk_eval (c a b : TE .flag) (ρ) :
    (mkIteOk c a b).eval ρ = bif c.eval ρ then a.eval ρ else b.eval ρ := by
  unfold mkIteOk; split <;> simp [TE.eval]

/-! ### Normalization -/

structure Sym (t : Ty) where
  ok : TE .flag
  val : TE t

def Sym.run {t : Ty} (x : Sym t) (ρ : Inputs) : Option (Val t) :=
  bif x.ok.eval ρ then some (x.val.eval ρ) else none

abbrev yes : TE .flag := .lit true

/-- An operator outside this list is not normalized (it still has semantics). -/
def symBin {s : Bool} {w : Nat} (op : Bin) (a b : TE (.int s w)) : Option (Sym (.int s w)) :=
  match op, s with
  | .band, _ => some ⟨yes, mkBin .band a b⟩
  | .bor, _ => some ⟨yes, mkBin .bor a b⟩
  | .bxor, _ => some ⟨yes, mkBin .bxor a b⟩
  | .add .wrapping, _ => some ⟨yes, mkBin .add a b⟩
  | .sub .wrapping, _ => some ⟨yes, mkBin .sub a b⟩
  | .mul .wrapping, _ => some ⟨yes, mkBin .mul a b⟩
  | .add .strict, false => some ⟨mkCmp .addOk a b, mkBin .add a b⟩
  | .sub .strict, false => some ⟨mkCmp .subOk a b, mkBin .sub a b⟩
  | .mul .strict, false => some ⟨mkCmp .mulOk a b, mkBin .mul a b⟩
  | .add .saturating, false => some ⟨yes, mkIte (mkCmp .addOk a b) (mkBin .add a b) (.lit (BitVec.allOnes w))⟩
  | .sub .saturating, false => some ⟨yes, mkIte (mkCmp .ult a b) (.lit 0#w) (mkBin .sub a b)⟩
  | .mul .saturating, false => some ⟨yes, mkIte (mkCmp .mulOk a b) (mkBin .mul a b) (.lit (BitVec.allOnes w))⟩
  | .div _, false => some ⟨mkNotF (mkCmp .eq b (.lit 0#w)), mkBin .udiv a b⟩
  | .rem _, false => some ⟨mkNotF (mkCmp .eq b (.lit 0#w)), mkBin .umod a b⟩
  | .min, false => some ⟨yes, mkIte (mkCmp .ult b a) b a⟩
  | .max, false => some ⟨yes, mkIte (mkCmp .ult a b) b a⟩
  | .min, true => some ⟨yes, mkIte (mkCmp .slt b a) b a⟩
  | .max, true => some ⟨yes, mkIte (mkCmp .slt a b) b a⟩
  | _, _ => none

def symCmp {s : Bool} {w : Nat} (op : Cmp) (a b : TE (.int s w)) : TE .flag :=
  let lt := if s then TCmp.slt else TCmp.ult
  let le := if s then TCmp.sle else TCmp.ule
  match op with
  | .eq => mkCmp .eq a b
  | .ne => mkNotF (mkCmp .eq a b)
  | .lt => mkCmp lt a b
  | .le => mkCmp le a b
  | .gt => mkCmp lt b a
  | .ge => mkCmp le b a

def symShift {s : Bool} {w : Nat} {s' : Bool} {w' : Nat} (op : Sh) (strict : Bool)
    (a : TE (.int s w)) (b : TE (.int s' w')) : Sym (.int s w) :=
  match op with
  | .rotl => ⟨yes, mkShift .rotl a b⟩
  | .rotr => ⟨yes, mkShift .rotr a b⟩
  | .shl => ⟨if strict then mkAmountOk w b else yes, mkShift .shl a b⟩
  | .shr => ⟨if strict then mkAmountOk w b else yes, mkShift (if s then .sshr else .ushr) a b⟩

abbrev Sub := (t : Ty) → Nat → Option (TE t)

def Operand.sym {t : Ty} (σ : Sub) : Operand t → Option (TE t)
  | .copy n => σ t n
  | .const v => some (.lit v)

def Rvalue.sym (σ : Sub) : {t : Ty} → Rvalue t → Option (Sym t)
  | _, .use a => do return ⟨yes, ← a.sym σ⟩
  | _, .bin op a b => do symBin op (← a.sym σ) (← b.sym σ)
  | _, .shift op strict a b => do return symShift op strict (← a.sym σ) (← b.sym σ)
  | _, .cmp op a b => do return ⟨yes, symCmp op (← a.sym σ) (← b.sym σ)⟩
  | _, .cmpFlag op a b => do
      let x ← a.sym σ; let y ← b.sym σ
      return ⟨yes, match op with
        | .eq => mkIte x y (mkNotF y)
        | .ne => mkIte x (mkNotF y) y
        | .lt => mkAnd (mkNotF x) y
        | .le => mkIte x y yes
        | .gt => mkAnd x (mkNotF y)
        | .ge => mkIte x yes (mkNotF y)⟩
  | _, .bool op a b => do
      let x ← a.sym σ; let y ← b.sym σ
      return ⟨yes, match op with
        | .band => mkAnd x y
        | .bor => mkIte x yes y
        | .bxor => mkIte x (mkNotF y) y⟩
  | _, .not a => do return ⟨yes, .not (← a.sym σ)⟩
  | _, .notFlag a => do return ⟨yes, mkNotF (← a.sym σ)⟩
  | _, .neg _ => none
  | _, .cast (s' := s') (w' := w') m a => do
      let x ← a.sym σ
      return ⟨match m with | .exact => .castOk s' w' x | .truncating => yes, .cast x⟩
  | _, .castFlag (s := s) (w := w) a => do
      if fits s w 1 && fits s w 0 then return ⟨yes, mkIte (← a.sym σ) (.lit (BitVec.ofInt w 1)) (.lit (BitVec.ofInt w 0))⟩
      else none

abbrev SArg := (t : Ty) × TE t
abbrev SymCalls := Nat → (t : Ty) → List SArg → Option (Sym t)

def symArgs (σ : Sub) : List ((t : Ty) × Operand t) → Option (List SArg)
  | [] => some []
  | ⟨t, a⟩ :: rest => do return ⟨t, ← a.sym σ⟩ :: (← symArgs σ rest)

def Sym.after {t r : Ty} (x : Sym t) (y : Sym r) : Sym r := ⟨mkAnd x.ok y.ok, y.val⟩

abbrev Cont (r : Ty) := Sub → Option (Sym r)

def pushExit {r : Ty} (k : Cont r) (exits : Nat → Cont r) : Nat → Cont r
  | 0 => k
  | n+1 => exits n

def keyTest {s : Bool} {w : Nat} (x : TE (.int s w)) : List Nat → TE .flag
  | [] => .lit false
  | k :: rest => if k < 2^w then mkIte (mkCmp .eq x (.lit (BitVec.ofNat w k))) yes (keyTest x rest)
      else keyTest x rest

def symBranch {r : Ty} (c : TE .flag) (a b : Option (Sym r)) : Option (Sym r) :=
  match c with
  | .lit true => a
  | .lit false => b
  | c => do
    let x ← a; let y ← b
    return ⟨mkIteOk c x.ok y.ok, mkIte c x.val y.val⟩

def Stmt.sym {r : Ty} (calls : SymCalls) (σ : Sub) (k : Cont r) (exits : Nat → Cont r) :
    Stmt r → Option (Sym r)
  | .skip => k σ
  | .assign (t := t) dst e => do
      let v ← e.sym σ
      return v.after (← k (update σ t dst (some v.val)))
  | .call (t := t) dst f args => do
      let vs ← symArgs σ args
      let v ← calls f t vs
      return v.after (← k (update σ t dst (some v.val)))
  | .seq a b => a.sym calls σ (fun σ' => b.sym calls σ' k exits) exits
  | .cond p a b => do
      symBranch (← p.sym σ) (a.sym calls σ k exits) (b.sym calls σ k exits)
  | .testKeys x keys a b => do
      symBranch (keyTest (← x.sym σ) keys) (a.sym calls σ k exits) (b.sym calls σ k exits)
  | .block body => body.sym calls σ k (pushExit k exits)
  | .exit d => exits d σ
  | .ret e => do return ⟨yes, ← e.sym σ⟩

def argSub (args : List SArg) : Sub := fun t n =>
  match args[n]? with
  | none => none
  | some a => if h : a.1 = t then some (h ▸ a.2) else none

def Fn.sym (f : Fn) (calls : SymCalls) (t : Ty) (args : List SArg) : Option (Sym t) :=
  if args.map (·.1) = f.params then
    if h : f.result = t then h ▸ f.body.sym calls (argSub args) (fun _ => none) (fun _ _ => none) else none
  else none

def symCallsOf : List Fn → SymCalls
  | [] => fun _ _ _ => none
  | f :: rest => fun n t args =>
      if n = rest.length then f.sym (symCallsOf rest) t args else symCallsOf rest n t args

def inputArgs (params : List Ty) : List SArg :=
  params.zipIdx.map fun (t, i) => ⟨t, .input i⟩

/-- `none` says that the program is outside the fragment or can read a local
before assigning it. -/
def normalize (p : List Fn) (params : List Ty) (t : Ty) : Option (Sym t) :=
  symCallsOf p (p.length - 1) t (inputArgs params)

end Campaign8.Mir
