import StaticLoop
import NormalizeV2

/-! From genuine compiler MIR to the exact linked ELF, for all register inputs. -/
namespace Campaign8.Mir
open Campaign6

/-- The calling convention: `u32` parameter `i` arrives in register `a_i`. -/
def regInputs (r : RegFile) : Inputs
  | .int _ w, n => (r (10 + n)).setWidth w
  | .flag, _ => false

def regArgs (n : Nat) (r : RegFile) : List Arg :=
  (List.range n).map fun i => ⟨u32, r (10 + i)⟩

def params (n : Nat) : List Ty := List.replicate n u32

theorem regArgs_eq (n : Nat) (r : RegFile) :
    evalSArgs (regInputs r) (inputArgs (params n)) = regArgs n r := by
  apply List.ext_getElem?
  intro i
  simp only [evalSArgs, inputArgs, params, regArgs, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_replicate]
  by_cases h : i < n
  · simp [h, TE.eval, regInputs]
  · simp [h]

/-- The machine and the compiler's MIR agree on every input. The three
hypotheses are checked per program: the normal form, the certificate computed
from the ELF bytes, and equality of the two total expressions. -/
theorem mir_to_elf (p : List Fn) (n : Nat) (x : Sym u32) (cert : Expr) (elf : List Nat) (fuel : Nat)
    (hn : normalize p (params n) u32 = some x)
    (hc : boundedCertificate elf fuel = some cert)
    (hok : ∀ r, x.ok.eval (regInputs r) = true)
    (he : ∀ r, Campaign6.eval r cert = x.val.eval (regInputs r))
    (r : RegFile) :
    runElf elf fuel r = runProgram p u32 (regArgs n r) := by
  rw [certified_bounded_elf elf fuel cert hc r, he, ← regArgs_eq, normalize_correct p _ _ x hn,
    Sym.run, hok]
  rfl

/-- The MIR program has no fault on any input. -/
theorem mir_total (p : List Fn) (n : Nat) (x : Sym u32)
    (hn : normalize p (params n) u32 = some x) (hok : ∀ r, x.ok.eval (regInputs r) = true)
    (r : RegFile) : ∃ v, runProgram p u32 (regArgs n r) = some v :=
  ⟨x.val.eval (regInputs r), by rw [← regArgs_eq, normalize_correct p _ _ x hn, Sym.run, hok]; rfl⟩

def tyText : Ty → String
  | .int s w => s!"(.int {s} {w})"
  | .flag => ".flag"

def TE.text : {t : Ty} → TE t → String
  | t, .input n => s!"(.input (t := {tyText t}) {n})"
  | .int _ w, .lit v => s!"(.lit {BitVec.toNat v}#{w})"
  | .flag, .lit v => s!"(.lit (t := .flag) {(v : Bool)})"
  | _, .bin op a b => s!"(.bin .{((reprStr op).splitOn ".").getLast!} {a.text} {b.text})"
  | _, .cmp (s := s) (w := w) op a b =>
      s!"(.cmp (s := {s}) (w := {w}) .{((reprStr op).splitOn ".").getLast!} {a.text} {b.text})"
  | _, .shift (s' := s') (w' := w') op a b =>
      s!"(.shift (s' := {s'}) (w' := {w'}) .{((reprStr op).splitOn ".").getLast!} {a.text} {b.text})"
  | _, .amountOk (s' := s') (w' := w') w b => s!"(.amountOk (s' := {s'}) (w' := {w'}) {w} {b.text})"
  | _, .not a => s!"(.not {a.text})"
  | _, .notF a => s!"(.notF {a.text})"
  | _, .andF a b => s!"(.andF {a.text} {b.text})"
  | _, .ite c a b => s!"(.ite {c.text} {a.text} {b.text})"
  | _, .cast (s := s) (w := w) a => s!"(.cast (s := {s}) (w := {w}) {a.text})"
  | _, .castOk (s := s) (w := w) s' w' a => s!"(.castOk (s := {s}) (w := {w}) {s'} {w'} {a.text})"

#print axioms mir_to_elf
#print axioms mir_total
end Campaign8.Mir
