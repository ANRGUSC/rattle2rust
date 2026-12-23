import Lean

/-! A translation-validation theorem for a typed, straight-line scalar
fragment. The source and lowered IR are different data types. The machine
decoder recognizes actual RV32IM instruction words, not symbolic results. -/
namespace Campaign5

abbrev W := BitVec 32

inductive SourceOp where
  | wrapAdd | wrapSub | wrapMul | xor | and | or
  deriving DecidableEq, Repr

-- A program accumulates its result in x, with read-only parameter y.
abbrev Program := List SourceOp

def sourceOp : SourceOp → W → W → W
  | .wrapAdd, x, y => x + y
  | .wrapSub, x, y => x - y
  | .wrapMul, x, y => x * y
  | .xor, x, y => x ^^^ y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y

def sourceEval (p : Program) (x y : W) : W :=
  p.foldl (fun a op => sourceOp op a y) x

inductive RustOp where
  | add | sub | mul | xor | and | or
  deriving DecidableEq, Repr

def lowerOp : SourceOp → RustOp
  | .wrapAdd => .add
  | .wrapSub => .sub
  | .wrapMul => .mul
  | .xor => .xor
  | .and => .and
  | .or => .or

def lower (p : Program) : List RustOp := p.map lowerOp

-- Rust u32 wrapping arithmetic and bitwise operators.
def rustOp : RustOp → W → W → W
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .xor, x, y => x ^^^ y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y

def rustEval (p : List RustOp) (x y : W) : W :=
  p.foldl (fun a op => rustOp op a y) x

theorem lowerOp_correct (op : SourceOp) (x y : W) :
    rustOp (lowerOp op) x y = sourceOp op x y := by cases op <;> rfl

theorem lowering_correct (p : Program) (x y : W) :
    rustEval (lower p) x y = sourceEval p x y := by
  induction p generalizing x with
  | nil => rfl
  | cons op rest ih =>
    change rustEval (lower rest) (rustOp (lowerOp op) x y) y =
      sourceEval rest (sourceOp op x y) y
    rw [lowerOp_correct, ih]

-- Exactly one instruction writing a0 from a0 and a1, with the two
-- operand orders admitted for commutative instructions. No branch or memory
-- operation is admitted; any unsupported encoding is refused.
inductive MachineOp where
  | add | addRev | sub | mul | mulRev | xor | xorRev
  | and | andRev | or | orRev
  deriving DecidableEq, Repr

def decodeWord : Nat → Option MachineOp
  | 0x00b50533 => some .add
  | 0x00a58533 => some .addRev
  | 0x40b50533 => some .sub
  | 0x02b50533 => some .mul
  | 0x02a58533 => some .mulRev
  | 0x00b54533 => some .xor
  | 0x00a5c533 => some .xorRev
  | 0x00b57533 => some .and
  | 0x00a5f533 => some .andRev
  | 0x00b56533 => some .or
  | 0x00a5e533 => some .orRev
  | _ => none

def machineOp : MachineOp → W → W → W
  | .add, a0, a1 => a0 + a1
  | .addRev, a0, a1 => a1 + a0
  | .sub, a0, a1 => a0 - a1
  | .mul, a0, a1 => a0 * a1
  | .mulRev, a0, a1 => a1 * a0
  | .xor, a0, a1 => a0 ^^^ a1
  | .xorRev, a0, a1 => a1 ^^^ a0
  | .and, a0, a1 => a0 &&& a1
  | .andRev, a0, a1 => a1 &&& a0
  | .or, a0, a1 => a0 ||| a1
  | .orRev, a0, a1 => a1 ||| a0

def normalize : MachineOp → RustOp
  | .add | .addRev => .add
  | .sub => .sub
  | .mul | .mulRev => .mul
  | .xor | .xorRev => .xor
  | .and | .andRev => .and
  | .or | .orRev => .or

theorem machineOp_correct (op : MachineOp) (x y : W) :
    machineOp op x y = rustOp (normalize op) x y := by
  cases op <;> first
    | rfl
    | exact BitVec.add_comm _ _
    | exact BitVec.mul_comm _ _
    | exact BitVec.xor_comm _ _
    | exact BitVec.and_comm _ _
    | exact BitVec.or_comm _ _
    | bv_decide

def machineEval (p : List MachineOp) (a0 a1 : W) : W :=
  p.foldl (fun a op => machineOp op a a1) a0

theorem machineEval_correct (p : List MachineOp) (x y : W) :
    machineEval p x y = rustEval (p.map normalize) x y := by
  induction p generalizing x with
  | nil => rfl
  | cons op rest ih =>
    change machineEval rest (machineOp op x y) y =
      rustEval (rest.map normalize) (rustOp (normalize op) x y) y
    rw [machineOp_correct, ih]

-- Convert exact little-endian instruction bytes into words. Refuse trailing
-- bytes, oversized byte values, and missing terminators.
def words : List Nat → Option (List Nat)
  | [] => some []
  | a::b::c::d::rest => do
    guard (a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256)
    let tail ← words rest
    return (a + 256*b + 65536*c + 16777216*d)::tail
  | _ => none

def decodeProgram : List Nat → Option (List MachineOp)
  | [] => none
  | w::ws => do
    if w = 0x00008067 then
      if ws.isEmpty then some [] else none -- jalr x0, 0(ra)
    else
      let op ← decodeWord w
      let tail ← decodeProgram ws
      return op::tail

def decodeBytes (b : List Nat) : Option (List MachineOp) :=
  (words b).bind decodeProgram

-- The validator checks only normalized instructions and termination, never
-- enumerates data inputs and never assumes the desired postcondition.
def validate (p : Program) (b : List Nat) : Bool :=
  match decodeBytes b with
  | none => false
  | some ops => decide (ops.map normalize = lower p)

def run (b : List Nat) (a0 a1 : W) : Option W :=
  (decodeBytes b).map (fun ops => machineEval ops a0 a1)

/-- Universal source-to-machine agreement for every admitted program and
    raw byte sequence accepted by the executable validator. -/
theorem validated_correct (p : Program) (b : List Nat)
    (h : validate p b = true) (x y : W) :
    run b x y = some (sourceEval p x y) := by
  unfold validate at h
  cases hd : decodeBytes b with
  | none => simp [hd] at h
  | some ops =>
    have hn : ops.map normalize = lower p := by simpa [hd] using h
    unfold run
    rw [hd]
    change some (machineEval ops x y) = some (sourceEval p x y)
    rw [machineEval_correct, hn, lowering_correct]

-- Select the only immutable RX PT_LOAD segment in a linked ELF32 little-
-- endian RISC-V executable at its entry address. The proof does not assume
-- the trusted Python translation or rustc correctly implemented the source.
def readLE (bytes : List Nat) (off size : Nat) : Nat :=
  ((bytes.drop off).take size).foldr (fun b n => b + 256*n) 0

def selectCode (bytes : List Nat) : Option (List Nat) := do
  let u := readLE bytes
  guard (bytes.length ≥ 84 ∧ u 0 4 = 0x464c457f ∧ u 4 3 = 0x010101)
  guard (u 16 2 = 2 ∧ u 18 2 = 243 ∧ u 20 4 = 1)
  guard (u 28 4 = 52 ∧ u 40 2 = 52 ∧ u 42 2 = 32 ∧ u 44 2 = 1)
  let ph := 52
  guard (u ph 4 = 1)
  let off := u (ph+4) 4
  let addr := u (ph+8) 4
  let size := u (ph+16) 4
  guard (addr = u 24 4 ∧ addr = u (ph+12) 4 ∧ addr % 4 = 0)
  guard (u (ph+20) 4 = size ∧ u (ph+24) 4 = 5 ∧ size > 0)
  guard (off+size ≤ bytes.length ∧ addr+size ≤ 2^32)
  return (bytes.drop off).take size

def validateElf (p : Program) (elf : List Nat) : Bool :=
  match selectCode elf with
  | none => false
  | some b => validate p b

def runElf (elf : List Nat) (x y : W) : Option W :=
  (selectCode elf).bind (fun b => run b x y)

theorem validated_elf_correct (p : Program) (elf : List Nat)
    (h : validateElf p elf = true) (x y : W) :
    runElf elf x y = some (sourceEval p x y) := by
  unfold validateElf at h
  cases hs : selectCode elf with
  | none => simp [hs] at h
  | some b =>
    have hv : validate p b = true := by simpa [hs] using h
    unfold runElf
    rw [hs]
    exact validated_correct p b hv x y

-- A generic contract interface. The original AnTT predicate and its source
-- interpretation must be related explicitly for each represented contract.
structure Contract where
  pre : W → W → Prop
  post : W → W → W → Prop

structure Corresponds (antt source : Contract) : Prop where
  domain : ∀ x y, antt.pre x y ↔ source.pre x y
  result : ∀ x y r, antt.post x y r ↔ source.post x y r

def Satisfies (p : Program) (c : Contract) : Prop :=
  ∀ x y, c.pre x y → c.post x y (sourceEval p x y)

/-- Composition: independent proof of source contract, explicit AnTT
    correspondence, and successful ELF validation imply that a terminating
    machine run exists and every returned result satisfies the original
    contract. No assumption of Rust compiler correctness or machine/source
    equality is needed from the caller. -/
theorem composed (p : Program) (elf : List Nat) (antt source : Contract)
    (hv : validateElf p elf = true)
    (hc : Corresponds antt source) (hp : Satisfies p source)
    (x y : W) (hpre : antt.pre x y) :
    ∃ r, runElf elf x y = some r ∧ antt.post x y r := by
  refine ⟨sourceEval p x y, validated_elf_correct p elf hv x y, ?_⟩
  exact (hc.result x y _).mpr (hp x y ((hc.domain x y).mp hpre))

theorem composed_every_return (p : Program) (elf : List Nat)
    (antt source : Contract) (hv : validateElf p elf = true)
    (hc : Corresponds antt source) (hp : Satisfies p source)
    (x y r : W) (hpre : antt.pre x y) (hr : runElf elf x y = some r) :
    antt.post x y r := by
  obtain ⟨r', he, hpost⟩ := composed p elf antt source hv hc hp x y hpre
  rw [hr] at he
  cases he
  exact hpost

-- Canonical source recognizer: only the exact rendering of a typed program
-- is accepted. This does not claim correspondence to arbitrary upstream MIR.
def renderOp (op : SourceOp) (a : String) : String :=
  match op with
  | .wrapAdd => "(" ++ a ++ ").wrapping_add(y)"
  | .wrapSub => "(" ++ a ++ ").wrapping_sub(y)"
  | .wrapMul => "(" ++ a ++ ").wrapping_mul(y)"
  | .xor => "(" ++ a ++ " ^ y)"
  | .and => "(" ++ a ++ " & y)"
  | .or => "(" ++ a ++ " | y)"

def renderSource (name : String) (p : Program) : String :=
  "#[total]\npub fn " ++ name ++ "(x: u32, y: u32) -> u32 {\n    " ++
    p.foldl (fun a op => renderOp op a) "x" ++ "\n}\n"

#print axioms lowering_correct
#print axioms machineEval_correct
#print axioms validated_correct
#print axioms validated_elf_correct
#print axioms composed
#print axioms composed_every_return
end Campaign5
