import Composition

/-! Campaign6: path-complete bounded translation validation of immutable
RV32IM leaf code. Source expressions are not instruction streams. Concrete
register execution and symbolic path exploration are separate functions. -/
namespace Campaign6
abbrev W := BitVec 32
abbrev RegFile := Nat → W

inductive Bin where
  | add | sub | mul | xor | band | bor | shl | shr | sltu
  | slt | sra | mulh | mulhu | mulhsu | div | divu | rem | remu
  deriving DecidableEq, Repr
inductive Cmp where
  | eq | ne | ltu | geu | lt | ge
  deriving DecidableEq, Repr

def bin : Bin → W → W → W
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .xor, x, y => x ^^^ y
  | .band, x, y => x &&& y
  | .bor, x, y => x ||| y
  | .shl, x, y => x <<< (y.toNat % 32)
  | .shr, x, y => x >>> (y.toNat % 32)
  | .sltu, x, y => if x < y then 1 else 0
  | .slt, x, y => if x.slt y then 1 else 0
  | .sra, x, y => x.sshiftRight (y.toNat % 32)
  | .mulh, x, y => (x.signExtend 64 * y.signExtend 64).extractLsb' 32 32
  | .mulhu, x, y => (x.zeroExtend 64 * y.zeroExtend 64).extractLsb' 32 32
  | .mulhsu, x, y => (x.signExtend 64 * y.zeroExtend 64).extractLsb' 32 32
  -- RISC-V M: division by zero returns all ones, remainder by zero the dividend
  | .div, x, y => if y == 0 then 0xffffffff else x.sdiv y
  | .divu, x, y => if y == 0 then 0xffffffff else x.udiv y
  | .rem, x, y => if y == 0 then x else x.srem y
  | .remu, x, y => if y == 0 then x else x.umod y

def cmp : Cmp → W → W → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .ltu, x, y => decide (x < y)
  | .geu, x, y => decide (x ≥ y)
  | .lt, x, y => x.slt y
  | .ge, x, y => !x.slt y

/-- A pure u32 expression with explicitly typed comparisons and value arms.
    Initial register identities are independent variables. -/
inductive Expr where
  | input (r : Nat)
  | lit (n : W)
  | op (op : Bin) (x y : Expr)
  | ite (c : Cmp) (x y yes no : Expr)
  deriving DecidableEq, Repr

def eval (regs : RegFile) : Expr → W
  | .input r => regs r
  | .lit n => n
  | .op op x y => bin op (eval regs x) (eval regs y)
  | .ite c x y a b => if cmp c (eval regs x) (eval regs y) then eval regs a else eval regs b

inductive Operand where
  | reg (r : Nat)
  | imm (v : W)
  deriving DecidableEq, Repr
inductive Inst where
  | alu (op : Bin) (rd rs : Nat) (rhs : Operand)
  | branch (c : Cmp) (rs rt dest : Nat)
  | jump (dest : Nat)
  | ret
  deriving DecidableEq, Repr

def field (w start len : Nat) : Nat := (w / 2^start) % 2^len

def signed (n width : Nat) : Int :=
  if n < 2^(width-1) then Int.ofNat n else Int.ofNat n - Int.ofNat (2^width)

def offsetPC (pc n width : Nat) : Option Nat := do
  let dest := Int.ofNat (4*pc) + signed n width
  guard (dest ≥ 0 ∧ dest % 4 = 0 ∧ dest < (2^32 : Int))
  return dest.toNat / 4

-- Writes only a0-a7 or t0-t6; all callee-saved and reserved registers
-- (including sp, ra) are preserved. x0 is read-only.
def writable (r : Nat) : Bool :=
  (5 ≤ r && r ≤ 7) || (10 ≤ r && r ≤ 17) || (28 ≤ r && r ≤ 31)

def decode (pc w : Nat) : Option Inst := do
  guard (w < 2^32)
  let opcode := field w 0 7
  let rd := field w 7 5
  let f3 := field w 12 3
  let rs := field w 15 5
  let rt := field w 20 5
  let f7 := field w 25 7
  if w = 0x00008067 then return .ret
  else if opcode = 0x33 then
    guard (writable rd)
    let op ← match f7, f3 with
      | 0, 0 => some Bin.add
      | 32, 0 => some Bin.sub
      | 1, 0 => some Bin.mul
      | 0, 4 => some Bin.xor
      | 0, 6 => some Bin.bor
      | 0, 7 => some Bin.band
      | 0, 1 => some Bin.shl
      | 0, 5 => some Bin.shr
      | 0, 3 => some Bin.sltu
      | 0, 2 => some Bin.slt
      | 32, 5 => some Bin.sra
      | 1, 1 => some Bin.mulh
      | 1, 2 => some Bin.mulhsu
      | 1, 3 => some Bin.mulhu
      | 1, 4 => some Bin.div
      | 1, 5 => some Bin.divu
      | 1, 6 => some Bin.rem
      | 1, 7 => some Bin.remu
      | _, _ => none
    return .alu op rd rs (.reg rt)
  else if opcode = 0x13 then
    guard (writable rd)
    let imm := BitVec.ofInt 32 (signed (field w 20 12) 12)
    match f3 with
    | 0 => return .alu .add rd rs (.imm imm)
    | 2 => return .alu .slt rd rs (.imm imm)
    | 3 => return .alu .sltu rd rs (.imm imm)
    | 4 => return .alu .xor rd rs (.imm imm)
    | 6 => return .alu .bor rd rs (.imm imm)
    | 7 => return .alu .band rd rs (.imm imm)
    | 1 => do
      guard (f7 = 0)
      return .alu .shl rd rs (.imm (BitVec.ofNat 32 rt))
    | 5 => do
      if f7 = 32 then return .alu .sra rd rs (.imm (BitVec.ofNat 32 rt))
      guard (f7 = 0)
      return .alu .shr rd rs (.imm (BitVec.ofNat 32 rt))
    | _ => none
  else if opcode = 0x37 then
    guard (writable rd)
    return .alu .add rd 0 (.imm (BitVec.ofNat 32 (field w 12 20 * 4096)))
  else if opcode = 0x63 then
    let c ← match f3 with
      | 0 => some Cmp.eq
      | 1 => some Cmp.ne
      | 4 => some Cmp.lt
      | 5 => some Cmp.ge
      | 6 => some Cmp.ltu
      | 7 => some Cmp.geu
      | _ => none
    let n := field w 31 1 * 4096 + field w 7 1 * 2048 +
      field w 25 6 * 32 + field w 8 4 * 2
    return .branch c rs rt (← offsetPC pc n 13)
  else if opcode = 0x6f then
    guard (rd = 0)
    let n := field w 31 1 * 1048576 + field w 12 8 * 4096 +
      field w 20 1 * 2048 + field w 21 10 * 2
    return .jump (← offsetPC pc n 21)
  else none

def decodeWords (ws : List Nat) : Option (List Inst) :=
  (ws.zipIdx).mapM fun (w, pc) => decode pc w

def decodeElf (elf : List Nat) : Option (List Inst) := do
  let bytes ← Campaign5.selectCode elf
  let words ← Campaign5.words bytes
  decodeWords words

def put (regs : Nat → α) (r : Nat) (v : α) : Nat → α :=
  fun i => if i = r then v else regs i

def read (regs : Nat → α) (zero : α) (r : Nat) : α :=
  if r = 0 then zero else regs r

def operandValue (regs : RegFile) : Operand → W
  | .reg r => read regs 0 r
  | .imm v => v

def operandExpr (regs : Nat → Expr) : Operand → Expr
  | .reg r => read regs (.lit 0) r
  | .imm v => .lit v

-- Concrete execution follows the branch chosen by machine register data.
-- Fuel is an upper bound on instruction count, including RET.
def run (p : List Inst) : Nat → Nat → RegFile → Option W
  | 0, _, _ => none
  | fuel+1, pc, regs =>
    match p[pc]? with
    | none => none
    | some .ret => some (regs 10)
    | some (.alu op rd rs rhs) =>
      run p fuel (pc+1) (put regs rd (bin op (read regs 0 rs) (operandValue regs rhs)))
    | some (.branch c rs rt dest) =>
      run p fuel (if cmp c (read regs 0 rs) (read regs 0 rt) then dest else pc+1) regs
    | some (.jump dest) => run p fuel dest regs

-- Symbolically explores *both* branch successors; no paths are discarded
-- based on input samples. Out-of-bounds PCs and exhausted paths reject.
def symbolic (p : List Inst) : Nat → Nat → (Nat → Expr) → Option Expr
  | 0, _, _ => none
  | fuel+1, pc, regs =>
    match p[pc]? with
    | none => none
    | some .ret => some (regs 10)
    | some (.alu op rd rs rhs) =>
      symbolic p fuel (pc+1) (put regs rd (.op op (read regs (.lit 0) rs) (operandExpr regs rhs)))
    | some (.branch c rs rt dest) => do
      let yes ← symbolic p fuel dest regs
      let no ← symbolic p fuel (pc+1) regs
      return .ite c (read regs (.lit 0) rs) (read regs (.lit 0) rt) yes no
    | some (.jump dest) => symbolic p fuel dest regs

theorem read_eval (r : Nat) (s : Nat → Expr) (input : RegFile) :
    eval input (read s (.lit 0) r) = read (fun i => eval input (s i)) 0 r := by
  by_cases h : r = 0 <;> simp [read, h, eval]

theorem operand_eval (rhs : Operand) (s : Nat → Expr) (input : RegFile) :
    eval input (operandExpr s rhs) = operandValue (fun i => eval input (s i)) rhs := by
  cases rhs with
  | reg r => exact read_eval r s input
  | imm v => rfl

theorem put_eval (s : Nat → Expr) (r : Nat) (e : Expr) (input : RegFile) :
    (fun i => eval input (put s r e i)) =
      put (fun i => eval input (s i)) r (eval input e) := by
  funext i
  by_cases h : i = r <;> simp [put, h]

/-- Universal path-complete simulation theorem, not a test or an axiom:
    acceptance guarantees termination within the fuel bound for every
    concrete valuation of every initial register. -/
theorem symbolic_correct (p : List Inst) (fuel pc : Nat) (s : Nat → Expr)
    (e : Expr) (h : symbolic p fuel pc s = some e) (input : RegFile) :
    run p fuel pc (fun i => eval input (s i)) = some (eval input e) := by
  induction fuel generalizing pc s e with
  | zero => simp [symbolic] at h
  | succ fuel ih =>
    cases hi : p[pc]? with
    | none => simp [symbolic, hi] at h
    | some inst =>
      cases inst with
      | ret =>
        have he : s 10 = e := by simpa [symbolic, hi] using h
        subst e
        simp [run, hi]
      | jump dest =>
        have hs : symbolic p fuel dest s = some e := by simpa [symbolic, hi] using h
        simpa [run, hi] using ih dest s e hs
      | alu op rd rs rhs =>
        have hs : symbolic p fuel (pc+1) (put s rd (.op op (read s (.lit 0) rs) (operandExpr s rhs))) = some e := by
          simpa [symbolic, hi] using h
        have hc := ih (pc+1) _ e hs
        rw [put_eval] at hc
        simpa only [run, hi, eval, read_eval, operand_eval] using hc
      | branch c rs rt dest =>
        cases hy : symbolic p fuel dest s with
        | none => simp [symbolic, hi, hy] at h
        | some yes =>
          cases hn : symbolic p fuel (pc+1) s with
          | none => simp [symbolic, hi, hy, hn] at h
          | some no =>
            have ee : Expr.ite c (read s (.lit 0) rs) (read s (.lit 0) rt) yes no = e := by
              simpa [symbolic, hi, hy, hn] using h
            subst e
            simp only [run, hi, eval, read_eval]
            split
            · exact ih dest s yes hy
            · exact ih (pc+1) s no hn

def certificate (elf : List Nat) (fuel : Nat) : Option Expr := do
  let p ← decodeElf elf
  symbolic p fuel 0 Expr.input

def runElf (elf : List Nat) (fuel : Nat) (regs : RegFile) : Option W := do
  let p ← decodeElf elf
  run p fuel 0 regs

theorem certified_elf (elf : List Nat) (fuel : Nat) (e : Expr)
    (h : certificate elf fuel = some e) (regs : RegFile) :
    runElf elf fuel regs = some (eval regs e) := by
  cases hp : decodeElf elf with
  | none => simp [certificate, hp] at h
  | some p =>
    have hs : symbolic p fuel 0 Expr.input = some e := by simpa [certificate, hp] using h
    have hc := symbolic_correct p fuel 0 Expr.input e hs regs
    simpa [runElf, hp, eval] using hc

structure Contract where
  pre : RegFile → Prop
  post : RegFile → W → Prop

structure Corresponds (antt source : Contract) : Prop where
  domain : ∀ regs, antt.pre regs ↔ source.pre regs
  result : ∀ regs r, antt.post regs r ↔ source.post regs r

def Satisfies (expr : Expr) (contract : Contract) : Prop :=
  ∀ regs, contract.pre regs → contract.post regs (eval regs expr)

/-- General composition theorem: the source interpretation, contract proof,
    and machine certificate may be supplied independently. The explicit
    expression-equivalence obligation bridges arbitrary optimization;
    unlike assuming compiler correctness, it can be proved in Lean. -/
theorem composed (src cert : Expr) (elf : List Nat) (fuel : Nat)
    (antt source : Contract) (hc : certificate elf fuel = some cert)
    (he : ∀ regs, eval regs cert = eval regs src)
    (hr : Corresponds antt source) (hs : Satisfies src source)
    (regs : RegFile) (pre : antt.pre regs) :
    ∃ r, runElf elf fuel regs = some r ∧ antt.post regs r := by
  refine ⟨eval regs src, ?_, (hr.result regs _).mpr (hs regs ((hr.domain regs).mp pre))⟩
  rw [certified_elf elf fuel cert hc regs, he]

theorem composed_every_return (src cert : Expr) (elf : List Nat) (fuel : Nat)
    (antt source : Contract) (hc : certificate elf fuel = some cert)
    (he : ∀ regs, eval regs cert = eval regs src)
    (hr : Corresponds antt source) (hs : Satisfies src source)
    (regs : RegFile) (pre : antt.pre regs) (r : W)
    (hret : runElf elf fuel regs = some r) : antt.post regs r := by
  obtain ⟨v, hv, post⟩ := composed src cert elf fuel antt source hc he hr hs regs pre
  rw [hret] at hv
  simpa using (Option.some.inj hv ▸ post)

#print axioms symbolic_correct
#print axioms certified_elf
#print axioms composed
#print axioms composed_every_return
end Campaign6
