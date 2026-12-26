import StaticLoop

/-! Independent executable semantics for the closed, typed scalar parser
    exports. Words and Boolean results have distinct syntax; Booleans are
    represented as 0 or 1 in the common value algebra. The exporter must
    preserve types and is an explicit trust boundary (not upstream MIR). -/
namespace Campaign6.Evaluation
open Campaign6

inductive SourceBin where
  | add | sub | mul | wrapAdd | wrapSub | wrapMul
  | div | rem | min | max | satAdd | satSub | absDiff | midpoint
  | band | bor | xor | shl | shr | wrapShl | wrapShr | rotateLeft | rotateRight
  | eq | ne | lt | le | gt | ge | land | lor
  deriving DecidableEq, Repr

inductive SourceExpr where
  | arg (reg : Nat)
  | word (value : W)
  | flag (value : Bool)
  | unaryNot (isFlag : Bool) (value : SourceExpr)
  | binary (op : SourceBin) (a b : SourceExpr)
  | select (cond yes no : SourceExpr)
  | seq (a b : SourceExpr)
  deriving Repr

def truth (w : W) : Bool := w != 0
def boolean (b : Bool) : W := if b then 1 else 0

def sourceBin : SourceBin → W → W → W
  | .add, a, b | .wrapAdd, a, b => a + b
  | .sub, a, b | .wrapSub, a, b => a - b
  | .mul, a, b | .wrapMul, a, b => a * b
  | .div, a, b => a.udiv b
  | .rem, a, b => a.umod b
  | .min, a, b => if a < b then a else b
  | .max, a, b => if a < b then b else a
  | .satAdd, a, b => if a.uaddOverflow b then 0xffffffff else a + b
  | .satSub, a, b => if a < b then 0 else a - b
  | .absDiff, a, b => if a < b then b - a else a - b
  | .midpoint, a, b => ((a.zeroExtend 33 + b.zeroExtend 33) >>> 1).extractLsb' 0 32
  | .band, a, b => a &&& b
  | .bor, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b.toNat
  | .shr, a, b => a >>> b.toNat
  | .wrapShl, a, b => a <<< (b.toNat % 32)
  | .wrapShr, a, b => a >>> (b.toNat % 32)
  | .rotateLeft, a, b => a.rotateLeft b.toNat
  | .rotateRight, a, b => a.rotateRight b.toNat
  | .eq, a, b => boolean (a == b)
  | .ne, a, b => boolean (a != b)
  | .lt, a, b => boolean (decide (a < b))
  | .le, a, b => boolean (decide (a ≤ b))
  | .gt, a, b => boolean (decide (b < a))
  | .ge, a, b => boolean (decide (b ≤ a))
  | .land, a, b => boolean (truth a && truth b)
  | .lor, a, b => boolean (truth a || truth b)

-- The result value is mathematical wrapping/bitvector arithmetic. Its use
-- requires an independent definedness theorem, including discarded effects.
def value (regs : RegFile) : SourceExpr → W
  | .arg i => regs i
  | .word v => v
  | .flag b => boolean b
  | .unaryNot f a => if f then boolean (!truth (value regs a)) else ~~~ (value regs a)
  | .binary op a b => sourceBin op (value regs a) (value regs b)
  | .select c a b => if truth (value regs c) then value regs a else value regs b
  | .seq _ b => value regs b

def opDefined : SourceBin → W → W → Bool
  | .add, a, b => !a.uaddOverflow b
  | .sub, a, b => !a.usubOverflow b
  | .mul, a, b => !a.umulOverflow b
  | .div, _, b | .rem, _, b => b != 0
  | .shl, _, b | .shr, _, b => decide (b < 32)
  | _, _, _ => true

def defined (regs : RegFile) : SourceExpr → Bool
  | .arg _ | .word _ | .flag _ => true
  | .unaryNot _ a => defined regs a
  | .binary .land a b => defined regs a && (if truth (value regs a) then defined regs b else true)
  | .binary .lor a b => defined regs a && (if truth (value regs a) then true else defined regs b)
  | .binary op a b => defined regs a && defined regs b && opDefined op (value regs a) (value regs b)
  | .select c a b => defined regs c && (if truth (value regs c) then defined regs a else defined regs b)
  | .seq a b => defined regs a && defined regs b

def runSource (regs : RegFile) (expr : SourceExpr) : Option W :=
  if defined regs expr then some (value regs expr) else none

/-- A total export and expression-equivalence proof, independently checked,
    yield the exact accepted machine result. -/
theorem exported_source_to_elf (src : SourceExpr) (cert : Campaign6.Expr)
    (elf : List Nat) (fuel : Nat) (hc : boundedCertificate elf fuel = some cert)
    (hdef : ∀ regs, defined regs src = true)
    (he : ∀ regs, Campaign6.eval regs cert = value regs src) (regs : RegFile) :
    runElf elf fuel regs = runSource regs src := by
  rw [certified_bounded_elf elf fuel cert hc regs, he]
  simp [runSource, hdef]

theorem partial_exported_source_to_elf (src : SourceExpr) (cert : Campaign6.Expr)
    (elf : List Nat) (fuel : Nat) (hc : boundedCertificate elf fuel = some cert)
    (he : ∀ regs, Campaign6.eval regs cert = value regs src)
    (regs : RegFile) (hdef : defined regs src = true) :
    runElf elf fuel regs = runSource regs src := by
  rw [certified_bounded_elf elf fuel cert hc regs, he]
  simp [runSource, hdef]

-- Controls: strict overflow, dead assignments, and short-circuited faults.
example : runSource (fun _ => 0) (.binary .add (.word 0xffffffff) (.word 1)) = none := by decide
example : runSource (fun _ => 0) (.seq (.binary .div (.word 1) (.word 0)) (.word 7)) = none := by decide
example : runSource (fun _ => 0) (.select (.flag false) (.binary .div (.word 1) (.word 0)) (.word 7)) = some 7 := by decide
example : runSource (fun _ => 0) (.binary .land (.flag false) (.binary .eq (.binary .div (.word 1) (.word 0)) (.word 0))) = some 0 := by decide
#print axioms exported_source_to_elf
#print axioms partial_exported_source_to_elf
end Campaign6.Evaluation
