import Bridge
import Clamp

namespace Campaign7.Clamp
open Campaign6
open Campaign6.Integration

open Lean in
elab "clamp_image" : term => do
  let data := (← IO.FS.readBinFile "clamp.elf").data.toList
  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))

set_option maxRecDepth 32000
set_option maxHeartbeats 0

def image : List Nat := clamp_image

def layout (n : Nat) : Option Nat :=
  if n = 0 then some 10 else if n = 1 then some 11 else none

def sourceExpr : Expr :=
  .ite .ltu (.input 10) (.input 11) (.input 10) (.input 11)

def certExpr : Expr :=
  .ite .ltu (.input 10) (.input 11) (.input 10) (.op .add (.input 11) (.lit 0))

theorem source_binding :
    Mir.FixtureClamp.sourceDigest = "92ee72bfcb6f537005da025cbf5459c2b73e7549d8a28afc2f775a1572c2cc49" ∧
    Mir.FixtureClamp.bodiesDigest = "cac7a2c0fa96f4a4d094069ed2ba8cfa80e3e508b6fdc7a2868882d967918002" ∧
    Mir.FixtureClamp.functionId = "723838bb93a7f5b5" := by decide +kernel

theorem source_shape :
    lowerTerm layout (Mir.FixtureClamp.body.compile (fun _ n => .var n)) = some sourceExpr := by
  simp [Mir.FixtureClamp.body, layout, sourceExpr, lowerTerm, lowerWord, lowerFlag, pred,
    Mir.Code.compile, Mir.Expr.subst, Mir.update]

theorem cert_shape : certificate image 32 = some certExpr := by decide +kernel

theorem expression_equal (r : RegFile) :
    Campaign6.eval r certExpr = Campaign6.eval r sourceExpr := by
  simp [certExpr, sourceExpr, Campaign6.eval, bin] <;> rfl

theorem every_register_file (r : RegFile) :
    runElf image 32 r = Mir.FixtureClamp.body.run (env layout r) :=
  mir_to_elf layout Mir.FixtureClamp.body sourceExpr certExpr image 32
    source_shape cert_shape expression_equal r

theorem every_structured_input (r : RegFile) :
    runElf image 32 r = Mir.FixtureClamp.rawBody.run (env layout r) := by
  rw [every_register_file, ← Mir.FixtureClamp.flatten_agrees, Mir.Stmt.flatten_correct]

theorem input_env (r : RegFile) : env layout r = Mir.inputs [r 10, r 11] := by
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

theorem all_inputs (r : RegFile) :
    runElf image 32 r =
      some (if (r 10).toNat < (r 11).toNat then r 10 else r 11) := by
  rw [every_register_file, input_env, Mir.FixtureClamp.exact]

/-- Independent Lean interpretation of the mathematical clamp contract.
The compiler-elaborated AnTT predicate correspondence is a separate layer. -/
def pre (r : RegFile) : Prop := 0 < (r 11).toNat

def post (r : RegFile) (v : W) : Prop :=
  v.toNat ≤ (r 11).toNat ∧
  ((v.toNat = (r 10).toNat) ↔ ((r 10).toNat ≤ (r 11).toNat)) ∧
  ((v.toNat = (r 11).toNat) ↔ ((r 11).toNat ≤ (r 10).toNat))

theorem value_post (r : RegFile) :
    post r (if (r 10).toNat < (r 11).toNat then r 10 else r 11) := by
  unfold post
  split <;> simp_all <;> omega

/-- Every input satisfying the positive ceiling precondition returns with
all three postcondition claims. The proof is not sampling QEMU cases. -/
theorem annotated_elf (r : RegFile) (_h : pre r) :
    ∃ v, runElf image 32 r = some v ∧ post r v :=
  ⟨_, all_inputs r, value_post r⟩

theorem annotated_mir (r : RegFile) (_h : pre r) :
    ∃ v, Mir.FixtureClamp.rawBody.run (env layout r) = some v ∧ post r v := by
  rw [← every_structured_input]
  exact annotated_elf r _h

#print axioms source_binding
#print axioms cert_shape
#print axioms expression_equal
#print axioms every_register_file
#print axioms every_structured_input
#print axioms all_inputs
#print axioms annotated_elf
#print axioms annotated_mir
end Campaign7.Clamp
