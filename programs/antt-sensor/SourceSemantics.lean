import Sensor

/-!
The two total Rattle functions in src/lib.rt. This module gives a semantics
to a small surface language with this fixed interface. A body computes on
u32. An ensures clause equates the result, interpreted as a natural number,
to an expression in unbounded arithmetic. The two evaluations are separate.
-/

namespace Weighted.Loop.Rattle
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def text : String := include_str "src/lib.rt"

/-- Every method call receives and returns a u32. A variable is a resolved
    parameter position, hence lookup during evaluation cannot fail. -/
inductive Body (n : Nat) where
  | arg (i : Fin n)
  | wrappingAdd (x y : Body n)
  | wrappingMul (x y : Body n)

inductive Formula (n : Nat) where
  | arg (i : Fin n)
  | lit (k : Nat)
  | add (x y : Formula n)
  | mul (x y : Formula n)
  | mod (x y : Formula n)
  | pow (x y : Formula n)

variable {n : Nat}

def Body.eval (ρ : Fin n → Word) : Body n → Word
  | .arg i => ρ i
  | .wrappingAdd x y => x.eval ρ + y.eval ρ
  | .wrappingMul x y => x.eval ρ * y.eval ρ

def Formula.eval (ρ : Fin n → Nat) : Formula n → Nat
  | .arg i => ρ i
  | .lit k => k
  | .add x y => x.eval ρ + y.eval ρ
  | .mul x y => x.eval ρ * y.eval ρ
  | .mod x y => x.eval ρ % y.eval ρ
  | .pow x y => x.eval ρ ^ y.eval ρ

structure FunctionDecl (arity : Nat) where
  ensures : Formula arity
  body : Body arity

def FunctionDecl.accepts (f : FunctionDecl n) (ρ : Fin n → Word) (out : Word) : Prop :=
  out.toNat = f.ensures.eval (fun i => (ρ i).toNat)

structure Program where
  weightFn : FunctionDecl 3
  advanceFn : FunctionDecl 2

def triple {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i.val == 0 then a else if i.val == 1 then b else c

def pair {α : Type} (a b : α) (i : Fin 2) : α :=
  if i.val == 0 then a else b

def Program.weighted (p : Program) (a b c : Word) : Word :=
  p.weightFn.body.eval (triple a b c)

def Program.advance (p : Program) (t a : Word) : Word :=
  p.advanceFn.body.eval (pair t a)

def sensor : Program where
  weightFn := {
    ensures := .mod (.mul (.mod (.add (.arg 0) (.arg 1)) (.pow (.lit 2) (.lit 32))) (.arg 2))
                     (.pow (.lit 2) (.lit 32))
    body := .wrappingMul (.wrappingAdd (.arg 0) (.arg 1)) (.arg 2)
  }
  advanceFn := {
    ensures := .mod (.add (.arg 0) (.arg 1)) (.pow (.lit 2) (.lit 32))
    body := .wrappingAdd (.arg 0) (.arg 1)
  }

/-- The stream harness calls the two source functions in sequence. -/
def step (p : Program) (t : Word) (s : Reading) : Word :=
  p.advance t (p.weighted s.left s.right s.ticks)

def run (p : Program) (t : Word) : List Reading → Word × Writes
  | [] => (t, [])
  | s :: ss =>
    let v := step p t s
    let later := run p v ss
    (later.1, (uartLine v).map (fun w => (0x60000000, w)) ++ later.2)

/- The grammar deliberately accepts only the layout and signatures used here.
   Each formula is an atom or a binary operation on two atoms. Parentheses
   nest formulas. The only modulus in the grammar is the power 2 ^ 32.
   A body is a variable followed by zero or more wrapping calls on variables.
   No token, including the final newline, is discarded. -/
namespace Syntax

abbrev Input := List Char
abbrev Parser (α : Type) := StateT Input Option α

def literal (s : String) : Parser Unit := do
  let xs ← get
  let chars := s.toList
  guard (xs.take chars.length == chars)
  set (xs.drop chars.length)

def resolve (id : Input) : (args : List String) → Option (Fin args.length)
  | [] => none
  | x :: xs =>
    if id == x.toList then some ⟨0, Nat.zero_lt_succ _⟩
    else (resolve id xs).map Fin.succ

def argument (args : List String) : Parser (Fin args.length) := do
  let xs ← get
  let id := xs.takeWhile Char.isAlpha
  let some i := resolve id args | failure
  set (xs.drop id.length)
  return i

def binary (atom : Parser (Formula n)) : Parser (Formula n) := do
  let x ← atom
  match ← get with
  | ' ' :: '+' :: ' ' :: xs => set xs; return .add x (← atom)
  | ' ' :: '*' :: ' ' :: xs => set xs; return .mul x (← atom)
  | ' ' :: '%' :: ' ' :: xs =>
    set xs
    literal "2 ^ 32"
    return .mod x (.pow (.lit 2) (.lit 32))
  | _ => return x

def formula (args : List String) : Nat → Parser (Formula args.length)
  | 0 => failure
  | fuel + 1 => binary do
    match ← get with
    | '(' :: xs =>
      set xs
      let x ← formula args fuel
      literal ")"
      return x
    | _ => return .arg (← argument args)

def calls (args : List String) : Nat → Body args.length → Parser (Body args.length)
  | 0, _ => failure
  | fuel + 1, x => do
    match ← get with
    | '.' :: rest =>
      set rest
      let op ← (literal "wrapping_add" *> pure Body.wrappingAdd)
            <|> (literal "wrapping_mul" *> pure Body.wrappingMul)
      literal "("
      let i ← argument args
      literal ")"
      calls args fuel (op x (.arg i))
    | _ => return x

def decl (name : String) (args : List String) : Parser (FunctionDecl args.length) := do
  literal "#[total]\npub fn "
  literal name
  literal "("
  literal (String.intercalate ", " (args.map fun id => id ++ ": u32"))
  literal ") -> u32\n    ensures { result ≡ "
  let post ← formula args 16
  literal " }\n{\n    "
  let code ← calls args 16 (.arg (← argument args))
  literal "\n}\n"
  return ⟨post, code⟩

def program : Parser Program := do
  let w ← decl "weighted" ["left", "right", "count"]
  literal "\n"
  let a ← decl "advance" ["total", "amount"]
  return ⟨w, a⟩

end Syntax

/- Canonical printing lets the certificate demand byte-for-byte agreement
   even when a different parenthesization would produce the same tree. -/
def Body.render (names : Fin n → String) : Body n → String
  | .arg i => names i
  | .wrappingAdd x y => x.render names ++ ".wrapping_add(" ++ y.render names ++ ")"
  | .wrappingMul x y => x.render names ++ ".wrapping_mul(" ++ y.render names ++ ")"

private def group (nested : Bool) (s : String) : String :=
  if nested then "(" ++ s ++ ")" else s

def Formula.render (names : Fin n → String) (nested : Bool) : Formula n → String
  | .arg i => names i
  | .lit k => toString k
  | .add x y => group nested (x.render names true ++ " + " ++ y.render names true)
  | .mul x y => group nested (x.render names true ++ " * " ++ y.render names true)
  | .mod x y => group nested (x.render names true ++ " % " ++ y.render names true)
  | .pow x y => x.render names true ++ " ^ " ++ y.render names true

def FunctionDecl.render (name : String) (args : List String)
    (f : FunctionDecl args.length) : String :=
  "#[total]\npub fn " ++ name ++ "(" ++
  String.intercalate ", " (args.map fun id => id ++ ": u32") ++
  ") -> u32\n    ensures { result ≡ " ++ f.ensures.render args.get false ++
  " }\n{\n    " ++ f.body.render args.get ++ "\n}\n"

def Program.render (p : Program) : String :=
  p.weightFn.render "weighted" ["left", "right", "count"] ++ "\n" ++
  p.advanceFn.render "advance" ["total", "amount"]

def parse (s : String) : Option Program := do
  let (p, []) ← Syntax.program.run s.toList | none
  guard (s == p.render)
  return p

theorem roundtrip (s : String) (p : Program) (h : parse s = some p) :
    s.toUTF8 = p.render.toUTF8 := by
  unfold parse at h
  cases res : Syntax.program.run s.toList with
  | none => simp [res] at h
  | some result =>
    obtain ⟨q, rest⟩ := result
    cases rest with
    | cons => simp [res] at h
    | nil =>
      rw [res] at h
      by_cases eq : s = q.render
      · have e : q = p := by simpa [guard, eq] using h
        rw [← e, eq]
      · simp [guard, eq] at h
        cases h

theorem parsed : parse text = some sensor := by rfl
#print axioms roundtrip
#print axioms parsed

/-- Generate the value after *each* wrapping call. -/
def Body.asFormula : Body n → Formula n
  | .arg i => .arg i
  | .wrappingAdd x y => .mod (.add x.asFormula y.asFormula) (.pow (.lit 2) (.lit 32))
  | .wrappingMul x y => .mod (.mul x.asFormula y.asFormula) (.pow (.lit 2) (.lit 32))

/-- This lemma applies to arbitrary trees of calls, at every arity. -/
theorem eval_asFormula (b : Body n) (ρ : Fin n → Word) :
    b.asFormula.eval (fun i => (ρ i).toNat) = (b.eval ρ).toNat := by
  induction b with
  | arg => rfl
  | wrappingAdd x y hx hy =>
    simp only [Body.asFormula, Formula.eval, Body.eval, hx, hy, BitVec.toNat_add]
  | wrappingMul x y hx hy =>
    simp only [Body.asFormula, Formula.eval, Body.eval, hx, hy, BitVec.toNat_mul]

theorem contract_iff (f : FunctionDecl n) (h : f.ensures = f.body.asFormula)
    (ρ : Fin n → Word) (out : Word) :
    f.accepts ρ out ↔ out = f.body.eval ρ := by
  unfold FunctionDecl.accepts
  rw [h, eval_asFormula]
  exact ⟨fun e => by simpa using congrArg (BitVec.ofNat 32) e, fun e => congrArg BitVec.toNat e⟩

theorem checked :
    sensor.weightFn.ensures = sensor.weightFn.body.asFormula ∧
    sensor.advanceFn.ensures = sensor.advanceFn.body.asFormula := ⟨rfl, rfl⟩

/-- The imported postconditions coincide even on arbitrary natural arguments. -/
theorem weighted_post (a b c : Nat) :
    sensor.weightFn.ensures.eval (triple a b c) = Sensor.weightedSpec a b c := rfl

theorem advance_post (t a : Nat) :
    sensor.advanceFn.ensures.eval (pair t a) = Sensor.advanceSpec t a := rfl

theorem weighted_correct (a b c out : Word) :
    out.toNat = Sensor.weightedSpec a.toNat b.toNat c.toNat ↔
    out = sensor.weighted a b c := by
  rw [← weighted_post]
  exact contract_iff sensor.weightFn checked.1 (triple a b c) out

theorem advance_correct (t a out : Word) :
    out.toNat = Sensor.advanceSpec t.toNat a.toNat ↔ out = sensor.advance t a := by
  rw [← advance_post]
  exact contract_iff sensor.advanceFn checked.2 (pair t a) out

/-- The independently parsed source and the generated body in Parsed.lean
    agree, via their respective postcondition proofs. -/
theorem weighted_eq (a b c : Word) :
    sensor.weighted a b c = _root_.weighted a b c :=
  (weighted_iff a b c _).mp ((weighted_correct a b c _).mpr rfl)

theorem advance_eq (t a : Word) :
    sensor.advance t a = _root_.advance t a :=
  (advance_iff t a _).mp ((advance_correct t a _).mpr rfl)

theorem step_eq (t : Word) (s : Reading) : step sensor t s = update t s := by
  let amount := sensor.weighted s.left s.right s.ticks
  have w := (weighted_correct s.left s.right s.ticks amount).mpr rfl
  have a := (advance_correct t amount (sensor.advance t amount)).mpr rfl
  unfold update
  rw [← w, ← a, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem run_eq (t : Word) (ss : List Reading) :
    run sensor t ss = specification t ss := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih => simp only [run, specification, step_eq, ih]

/-- A single parsed witness implements both public functions for all u32
    inputs and gives the same result and ordered stores on every stream. -/
theorem source_agreement :
    ∃ p, parse text = some p ∧
      (∀ a b c, p.weighted a b c = _root_.weighted a b c) ∧
      (∀ t a, p.advance t a = _root_.advance t a) ∧
      (∀ t ss, run p t ss = specification t ss) :=
  ⟨sensor, parsed, weighted_eq, advance_eq, run_eq⟩

theorem rattle_loop (m : Memory) (ss : List Reading) (r : Registers)
    (ne : ss ≠ []) (ok : uartConstants r) (data : layout m (r 9) (r 26) ss) :
    ∃ p, parse text = some p ∧
      executeLoop m ss.length r = some (run p (r 8) ss) := by
  obtain ⟨p, hp, _, _, agree⟩ := source_agreement
  exact ⟨p, hp, by rw [agree, source_loop m ss r ne ok data]⟩

theorem rattle_boot (r : Registers) :
    ∃ p, parse text = some p ∧
      runLoaded linkedSegment r =
        some ((run p (BitVec.ofNat 32 0xfffffffa) fixture).1,
              (run p (BitVec.ofNat 32 0xfffffffa) fixture).2 ++ endWrites,
              pcAt 0x160) := by
  obtain ⟨p, hp, _, _, agree⟩ := source_agreement
  exact ⟨p, hp, by rw [agree, source_boot r]⟩

#print axioms eval_asFormula
#print axioms contract_iff
#print axioms checked
#print axioms weighted_post
#print axioms advance_post
#print axioms weighted_correct
#print axioms advance_correct
#print axioms weighted_eq
#print axioms advance_eq
#print axioms step_eq
#print axioms run_eq
#print axioms source_agreement
#print axioms rattle_loop
#print axioms rattle_boot

end Weighted.Loop.Rattle

open Lean Weighted.Loop Weighted.Loop.Rattle in
run_cmd do
  let env ← getEnv
  for (name, required) in [
      (``rattle_boot, ``source_boot), (``rattle_boot, ``source_agreement),
      (``rattle_loop, ``source_loop), (``rattle_loop, ``source_agreement),
      (``source_agreement, ``parsed), (``source_agreement, ``weighted_eq),
      (``source_agreement, ``advance_eq), (``source_agreement, ``run_eq),
      (``weighted_eq, ``weighted_iff), (``weighted_eq, ``weighted_correct),
      (``advance_eq, ``advance_iff), (``advance_eq, ``advance_correct),
      (``run_eq, ``step_eq), (``step_eq, ``weighted_correct), (``step_eq, ``advance_correct),
      (``weighted_correct, ``weighted_post), (``advance_correct, ``advance_post),
      (``weighted_correct, ``checked), (``advance_correct, ``checked),
      (``weighted_correct, ``contract_iff), (``advance_correct, ``contract_iff),
      (``contract_iff, ``eval_asFormula)] do
    let some d := env.find? name | throwError "missing {name}"
    let some body := d.value? true | throwError "missing proof {name}"
    unless body.getUsedConstants.contains required do
      throwError "missing dependency {name} -> {required}"
  logInfo "Verified Rattle source dependencies"
