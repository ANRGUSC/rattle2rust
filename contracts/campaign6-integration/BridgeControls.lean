import Bridge

namespace Campaign6.Integration.Controls
open Campaign6.Integration
open Campaign6

def layout (n : Nat) : Option Nat :=
  if n = 0 then some 10 else if n = 1 then some 11 else none

def arithmetic : Mir.Code 32 :=
  .assign 2 (.bin .wrappingAdd (.var 0) (.var 1))
    (.ret (.bin .bxor (.var 2) (.var 0)))

def strictDead : Mir.Code 32 :=
  .assign 2 (.bin .add (.var 0) (.var 1)) (.ret (.word 0))

def badLocal : Mir.Code 32 := .ret (.var 2)

def branch : Mir.Code 32 :=
  .branch (.cmp .lt (.var 0) (.var 1)) (.ret (.var 0)) (.ret (.var 1))

example : lowerTerm layout (arithmetic.compile (fun _ n => .var n)) =
  some (.op .xor (.op .add (.input 10) (.input 11)) (.input 10))  := by simp [arithmetic, layout, lowerTerm, lowerWord, binOp, Mir.Code.compile, Mir.Expr.subst, Mir.update]

example : lowerTerm layout (branch.compile (fun _ n => .var n)) =
  some (.ite .ltu (.input 10) (.input 11) (.input 10) (.input 11))  := by simp [branch, layout, lowerTerm, lowerWord, lowerFlag, pred, Mir.Code.compile, Mir.Expr.subst]

-- A dead assignment can still fault: rejection is required, not optional.
example : lowerTerm layout (strictDead.compile (fun _ n => .var n)) = none  := by simp [strictDead, layout, lowerTerm, lowerWord, binOp, Mir.Code.compile, Mir.Expr.subst]
example : strictDead.run (env layout (fun _ => 0xffffffff)) = none := by decide
example : lowerTerm layout (badLocal.compile (fun _ n => .var n)) = none  := by simp [badLocal, layout, lowerTerm, lowerWord, Mir.Code.compile, Mir.Expr.subst]

theorem arithmetic_all_inputs (r : RegFile) :
    arithmetic.run (env layout r) = some ((r 10 + r 11) ^^^ r 10) := by
  rw [← Mir.compile_inputs_correct arithmetic (env layout r)]
  exact lowerTerm_sound layout _ (.op .xor (.op .add (.input 10) (.input 11)) (.input 10)) (by simp [arithmetic, layout, lowerTerm, lowerWord, binOp, Mir.Code.compile, Mir.Expr.subst, Mir.update]) r

#print axioms arithmetic_all_inputs
end Campaign6.Integration.Controls
