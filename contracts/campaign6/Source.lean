import Symbolic
namespace Campaign6

def argNames : List String := ["x", "y", "z", "w", "a", "b", "c", "d"]

-- Exact recognizer for our independently interpreted canonical u32
-- fragment. This deliberately rejects arbitrary or noncanonical source
-- rather than trusting the existing Python parser or compiler output.
def renderExpr (arity : Nat) : Expr → Option String
  | .input r => do
    guard (10 ≤ r ∧ r < 10 + arity)
    argNames[r-10]?
  | .lit n => some (toString n.toNat)
  | .op op a b => do
    let x ← renderExpr arity a
    let y ← renderExpr arity b
    match op with
    | .add => return "(" ++ x ++ ").wrapping_add(" ++ y ++ ")"
    | .sub => return "(" ++ x ++ ").wrapping_sub(" ++ y ++ ")"
    | .mul => return "(" ++ x ++ ").wrapping_mul(" ++ y ++ ")"
    | .xor => return "(" ++ x ++ " ^ " ++ y ++ ")"
    | .band => return "(" ++ x ++ " & " ++ y ++ ")"
    | .bor => return "(" ++ x ++ " | " ++ y ++ ")"
    | .shl => return "(" ++ x ++ ").wrapping_shl(" ++ y ++ ")"
    | .shr => return "(" ++ x ++ ").wrapping_shr(" ++ y ++ ")"
    | _ => none
  | .ite c a b yes no => do
    let x ← renderExpr arity a
    let y ← renderExpr arity b
    let a' ← renderExpr arity yes
    let b' ← renderExpr arity no
    let cmpOp ← match c with
      | .eq => some " == "
      | .ne => some " != "
      | .ltu => some " < "
      | .geu => some " >= "
      | _ => none
    return "(if " ++ x ++ cmpOp ++ y ++ " { " ++ a' ++ " } else { " ++ b' ++ " })"

def renderSource (name : String) (arity : Nat) (body : Expr) : Option String := do
  guard (arity ≤ 8 ∧ arity > 0)
  guard (name.length > 0 ∧ name.toList.all (fun c => c.isAlpha || c == '_'))
  let expr ← renderExpr arity body
  let args := String.intercalate ", " ((argNames.take arity).map (· ++ ": u32"))
  return "#[total]\npub fn " ++ name ++ "(" ++ args ++ ") -> u32 {\n    " ++ expr ++ "\n}\n"

/-- Exact source text and machine bytes, linked through a proof of expression
    equivalence. The equivalence is a Lean obligation, not a trusted
    comparison of finite samples. -/
theorem source_elf_correct (name : String) (arity : Nat) (src cert : Expr)
    (raw : String) (elf : List Nat) (fuel : Nat)
    (hr : renderSource name arity src = some raw)
    (hc : certificate elf fuel = some cert)
    (he : ∀ regs, eval regs cert = eval regs src) (regs : RegFile) :
    renderSource name arity src = some raw ∧
      runElf elf fuel regs = some (eval regs src) := by
  refine ⟨hr, ?_⟩
  rw [certified_elf elf fuel cert hc regs, he]

/-- Composition also supports partial source or MIR semantics, e.g. strict
    arithmetic may fault outside the source contract. No successful return
    is asserted outside the correspondence's precondition. -/
theorem composed_partial (sourceSem : RegFile → Option W) (cert : Expr)
    (elf : List Nat) (fuel : Nat) (antt source : Contract)
    (hc : certificate elf fuel = some cert)
    (he : ∀ regs, source.pre regs → sourceSem regs = some (eval regs cert))
    (hr : Corresponds antt source)
    (hs : ∀ regs r, source.pre regs → sourceSem regs = some r → source.post regs r)
    (regs : RegFile) (pre : antt.pre regs) :
    ∃ r, sourceSem regs = some r ∧ runElf elf fuel regs = some r ∧ antt.post regs r := by
  have hp := (hr.domain regs).mp pre
  refine ⟨eval regs cert, he regs hp, certified_elf elf fuel cert hc regs, ?_⟩
  exact (hr.result regs _).mpr (hs regs _ hp (he regs hp))

-- Text serialization is for proof generation only. The resulting
-- certificate is always kernel-rechecked against exact ELF bytes.
def leanExpr : Expr → String
  | .input r => "(.input " ++ toString r ++ ")"
  | .lit n => "(.lit (BitVec.ofNat 32 " ++ toString n.toNat ++ "))"
  | .op op x y => "(.op ." ++ reprStr op |>.replace "Campaign6.Bin." "" |>.append (" " ++ leanExpr x ++ " " ++ leanExpr y ++ ")")
  | .ite c x y a b => "(.ite ." ++ reprStr c |>.replace "Campaign6.Cmp." "" |>.append (" " ++ leanExpr x ++ " " ++ leanExpr y ++ " " ++ leanExpr a ++ " " ++ leanExpr b ++ ")")

-- This source contract is an explicit portable interpretation, not a claim
-- about the original AnTT elaborator.
def selectContract : Contract :=
  ⟨fun regs => regs 10 = regs 11, fun regs r => r = regs 12⟩

def selectExpr : Expr := .ite .eq (.input 10) (.input 11) (.input 12) (.input 10)

def selectText : String :=
  "#[total]\npub fn selectequal(x: u32, y: u32, z: u32) -> u32\n    requires { x ≡ y }\n    ensures { result ≡ z }\n{\n    (if x == y { z } else { x })\n}\n"

theorem select_satisfies : Satisfies selectExpr selectContract := by
  intro regs h
  change regs 10 = regs 11 at h
  simp [selectExpr, selectContract, eval, cmp, h]

#print axioms source_elf_correct
#print axioms composed_partial
#print axioms select_satisfies
end Campaign6
