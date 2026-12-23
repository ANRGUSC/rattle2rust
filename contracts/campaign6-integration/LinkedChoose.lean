import Bridge
import Choose

namespace Campaign6.Integration.Choose
open Campaign6
open Campaign6.Integration
open Lean in
elab "choose_image" : term => do
  let data := (← IO.FS.readBinFile "choose.elf").data.toList
  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))

set_option maxRecDepth 32000
set_option maxHeartbeats 0

def image : List Nat := choose_image

def layout (n : Nat) : Option Nat :=
  if n = 0 then some 10 else if n = 1 then some 11 else none

def sourceExpr : Expr :=
  .ite .ltu (.input 10) (.input 11) (.op .xor (.input 10) (.input 11)) (.input 11)

def certExpr : Expr :=
  .op .xor (.op .band (.op .sub (.lit 0) (.op .sltu (.input 10) (.input 11))) (.input 10)) (.input 11)

theorem source_shape :
    lowerTerm layout (Mir.FixtureChoose.body.compile (fun _ n => .var n)) = some sourceExpr := by
  simp [Mir.FixtureChoose.body, layout, sourceExpr, lowerTerm, lowerWord, lowerFlag, binOp, pred,
    Mir.Code.compile, Mir.Expr.subst, Mir.update]

theorem cert_shape : certificate image 32 = some certExpr := by decide +kernel

theorem mask_select (x y : W) :
    ((0 - (if x < y then 1 else 0)) &&& x) ^^^ y =
    (if decide (x < y) = true then x ^^^ y else y) := by
  by_cases h : x < y
  · simp [h, BitVec.zero_sub, BitVec.neg_one_eq_allOnes]
    exact BitVec.allOnes_and (w := 32)
  · simp [h]

theorem expression_equal (r : RegFile) :
    Campaign6.eval r certExpr = Campaign6.eval r sourceExpr := by
  simp only [certExpr, sourceExpr, Campaign6.eval, bin, cmp]
  exact mask_select (r 10) (r 11)

theorem every_register_file (r : RegFile) :
    runElf image 32 r = Mir.FixtureChoose.body.run (env layout r) :=
  mir_to_elf layout Mir.FixtureChoose.body sourceExpr certExpr image 32 source_shape cert_shape expression_equal r

theorem every_structured_input (r : RegFile) :
    runElf image 32 r = Mir.FixtureChoose.rawBody.run (env layout r) := by
  rw [every_register_file, ← Mir.FixtureChoose.flatten_agrees, Mir.Stmt.flatten_correct]

theorem all_inputs (r : RegFile) :
    runElf image 32 r =
      some (if (r 10).toNat < (r 11).toNat then r 10 ^^^ r 11 else r 11) := by
  rw [every_register_file]
  have h : env layout r = Mir.inputs [r 10, r 11] := by
    funext t n
    cases t with
    | flag => rfl
    | word =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n => rfl
  rw [h, Mir.FixtureChoose.exact]

#print axioms cert_shape
#print axioms expression_equal
#print axioms every_register_file
#print axioms every_structured_input
#print axioms all_inputs

end Campaign6.Integration.Choose
