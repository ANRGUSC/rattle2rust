import Mir

/-! Structured, loop-free subset of upstream MIR, including explicit exits
from blocks. The CPS pass below is checked against this independent execution
relation. It is not a proof that the wire parser/adapter decodes bytes correctly. -/

namespace Campaign6.Mir

inductive Stmt (w : Nat) : Type where
  | skip
  | assign {t : MTy} : Nat → Expr w t → Stmt w
  | seq : Stmt w → Stmt w → Stmt w
  | cond : Expr w .flag → Stmt w → Stmt w → Stmt w
  | block : Stmt w → Stmt w
  | exit : Nat → Stmt w
  | ret : Expr w .word → Stmt w

inductive Flow (w : Nat) : Type where
  | next : Env w → Flow w
  | exit : Nat → Env w → Flow w
  | ret : BitVec w → Flow w

def Stmt.exec {w : Nat} (env : Env w) : Stmt w → Option (Flow w)
  | .skip => some (.next env)
  | .assign (t := t) dst e => do
      let v ← e.eval env
      some (.next (update env t dst (some v)))
  | .seq s rest => do
      match ← s.exec env with
      | .next ρ => rest.exec ρ
      | .exit d ρ => some (.exit d ρ)
      | .ret v => some (.ret v)
  | .cond pred yes no => do
      let b ← pred.eval env
      if b = true then yes.exec env else no.exec env
  | .block body => do
      match ← body.exec env with
      | .next ρ | .exit 0 ρ => some (.next ρ)
      | .exit (d+1) ρ => some (.exit d ρ)
      | .ret v => some (.ret v)
  | .exit d => some (.exit d env)
  | .ret e => do some (.ret (← e.eval env))

abbrev Exits (w : Nat) := Nat → Code w

def pushExit {w : Nat} (tail : Code w) (exits : Exits w) : Exits w
  | 0 => tail
  | n+1 => exits n

/-- Continuation-based flattening preserves execution order, branch suffixes,
and nested block exits. No loop/function call/implicit break is represented. -/
def Stmt.lower {w : Nat} (tail : Code w) (exits : Exits w) : Stmt w → Code w
  | .skip => tail
  | .assign dst e => .assign dst e tail
  | .seq s rest => s.lower (rest.lower tail exits) exits
  | .cond pred yes no => .branch pred (yes.lower tail exits) (no.lower tail exits)
  | .block body => body.lower tail (pushExit tail exits)
  | .exit n => exits n
  | .ret e => .ret e

def Flow.finish {w : Nat} (tail : Code w) (exits : Exits w) :
    Flow w → Option (BitVec w)
  | .next ρ => tail.run ρ
  | .exit n ρ => (exits n).run ρ
  | .ret v => some v

/-- Compositional theorem for flattening structured control. The continuation
and exits are arbitrary, so this also covers nested blocks and conditionals. -/
theorem Stmt.lower_correct {w : Nat} (s : Stmt w) (env : Env w)
    (tail : Code w) (exits : Exits w) :
    (s.lower tail exits).run env = (s.exec env).bind (Flow.finish tail exits) := by
  induction s generalizing env tail exits with
  | skip => rfl
  | assign dst e =>
      simp only [Stmt.lower, Stmt.exec, Code.run]
      cases e.eval env <;> rfl
  | seq a b ha hb =>
      rw [Stmt.lower, ha, Stmt.exec]
      cases ea : a.exec env with
      | none => rfl
      | some f =>
          cases f with
          | next ρ => exact hb ρ tail exits
          | exit | ret => rfl
  | cond pred yes no hy hn =>
      simp only [Stmt.lower, Stmt.exec, Code.run]
      cases hp : pred.eval env with
      | none => rfl
      | some p =>
          cases p with
          | false => exact hn env tail exits
          | true => exact hy env tail exits
  | block body ih =>
      rw [Stmt.lower, ih, Stmt.exec]
      cases body.exec env with
      | none => rfl
      | some flow =>
          cases flow with
          | next | ret => rfl
          | exit n ρ => cases n <;> rfl
  | exit => rfl
  | ret e =>
      simp only [Stmt.lower, Stmt.exec, Code.run]
      cases e.eval env <;> rfl

/-- Function boundary: missing return or escaping the outermost block is a
fault. The adapter rejects either before generating a supported fixture. -/
def invalid {w : Nat} : Code w := .ret .fault

def Stmt.flatten {w : Nat} (s : Stmt w) : Code w :=
  s.lower invalid (fun _ => invalid)

def Stmt.run {w : Nat} (s : Stmt w) (env : Env w) : Option (BitVec w) :=
  (s.exec env).bind fun
    | .next _ | .exit _ _ => none
    | .ret v => some v

theorem Stmt.flatten_correct {w : Nat} (s : Stmt w) (env : Env w) :
    s.flatten.run env = s.run env := by
  rw [Stmt.flatten, Stmt.lower_correct, Stmt.run]
  cases s.exec env with
  | none => rfl
  | some f => cases f <;> rfl

theorem Stmt.normalize_correct {w : Nat} (s : Stmt w) (env : Env w) :
    (s.flatten.compile (fun _ n => .var n)).run env = s.run env := by
  rw [compile_inputs_correct, Stmt.flatten_correct]

#print axioms Stmt.lower_correct
#print axioms Stmt.normalize_correct
end Campaign6.Mir
