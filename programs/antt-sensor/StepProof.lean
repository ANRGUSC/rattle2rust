-- The driver step_proof.py fills one marked gap with numeric witnesses,
-- one kernel reduction per instruction, and a balanced composition.
import ElfImage

/- Single-instruction semantics for the sensor's RV32IMC subset. The only
   data reads are aligned words of immutable IRAM. The stack is disjoint and
   write-only on this path, so the log suffices to model its effects.
   Unsupported instructions, addresses, and WFI have no successor. -/
namespace Weighted.Loop.Steps
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option autoImplicit false

structure Image where
  origin : Nat
  size : Nat
  data : Nat

def image (entry : Nat) (bytes : List Nat) : Image :=
  ⟨entry, bytes.length, bytes.foldr (fun b tail => b + (tail <<< 8)) 0⟩

structure State where
  pc : Nat
  bank : Nat  -- register i occupies bits [32*i, 32*i+32)
  loads : List Nat
  stores : List (Nat × Nat)  -- both logs are in reverse order

def field (x i n : Nat) := (x >>> i) % (1 <<< n)
def low (x : Nat) := x % 0x100000000
def target (x : Nat) := low x / 2 * 2
def sx (x n : Nat) :=
  if x < (1 <<< (n - 1)) then x else 0x100000000 - (1 <<< n) + x

def read (im : Image) (p n : Nat) : Option Nat :=
  if im.origin ≤ p && p + n ≤ im.origin + im.size then
    some (field im.data (8 * (p - im.origin)) (8 * n))
  else none

def reg (s : State) (i : Nat) := low (s.bank >>> (32 * i))

def wr (s : State) (d v : Nat) : Option State :=
  if d == 0 then some s else
    let k := 32 * d
    some {s with bank := s.bank - (reg s d <<< k) + (low v <<< k)}

def lw (im : Image) (s : State) (p d : Nat) : Option State := do
  guard (p % 4 == 0)
  let word ← read im p 4
  wr {s with loads := p :: s.loads} d word

def sw (s : State) (p v : Nat) : Option State :=
  if p == 0x60000000 || (0x3fcbffd0 ≤ p && p < 0x3fcc0000 && p % 4 == 0) then
    some {s with stores := (p, v) :: s.stores}
  else none

def compressed (im : Image) (s : State) (x : Nat) : Option State :=
  let q := x % 4
  let f := x >>> 13
  let d := field x 7 5
  let b := field x 2 5
  let hi := field x 12 1
  let i := sx (hi * 32 + b) 6
  let a' := 8 + field x 7 3
  let b' := 8 + field x 2 3
  let r := reg s
  let n := {s with pc := low (s.pc + 2)}
  if q == 0 && (f == 2 || f == 6) then -- C.LW, C.SW
    let off := 4 * field x 6 1 + 8 * field x 10 3 + 64 * field x 5 1
    let p := low (r a' + off)
    if f == 2 then lw im n p b' else sw n p (r b')
  else if q == 1 && f == 0 && d != 0 then wr n d (r d + i) -- C.ADDI
  else if q == 1 && f == 2 && d != 0 then wr n d i -- C.LI
  else if q == 1 && f == 3 && d == 2 then -- C.ADDI16SP
    let off := hi * 512 + 128 * field x 3 2 + 64 * field x 5 1 +
               32 * field x 2 1 + 16 * field x 6 1
    if off == 0 then none else wr n 2 (r 2 + sx off 10)
  else if q == 1 && f == 4 && field x 10 3 == 0 then wr n a' (r a' >>> b) -- C.SRLI
  else if q == 1 && f == 5 then -- C.J
    let off := hi * 2048 + 1024 * field x 8 1 + 256 * field x 9 2 +
               128 * field x 6 1 + 64 * field x 7 1 + 32 * field x 2 1 +
               16 * field x 11 1 + 2 * field x 3 3
    some {s with pc := low (s.pc + sx off 12)}
  else if q == 2 && f == 4 && d != 0 && b == 0 && hi == 0 then -- C.JR
    some {s with pc := target (r d)}
  else if q == 2 && f == 4 && d != 0 && b != 0 then -- C.MV, C.ADD
    wr n d (if hi == 0 then r b else r d + r b)
  else if q == 2 && f == 6 then -- C.SWSP
    sw n (low (r 2 + 4 * field x 9 4 + 64 * field x 7 2)) (r b)
  else none

def wide (im : Image) (s : State) (x : Nat) : Option State :=
  let op := x % 128
  let d := field x 7 5
  let f := field x 12 3
  let a := reg s (field x 15 5)
  let b := reg s (field x 20 5)
  let top := x >>> 25
  let imm := sx (x >>> 20) 12
  let next := low (s.pc + 4)
  let n := {s with pc := next}
  if op == 0x37 then wr n d ((x >>> 12) <<< 12) -- LUI
  else if op == 0x17 then wr n d (s.pc + ((x >>> 12) <<< 12)) -- AUIPC
  else if op == 0x67 && f == 0 then wr {s with pc := target (a + imm)} d next
  else if op == 0x13 && f == 0 then wr n d (a + imm)
  else if op == 0x13 && f == 1 && top == 0 then wr n d (a <<< imm)
  else if op == 0x13 && f == 5 && top == 0 then wr n d (a >>> imm)
  -- ANDI with the only two low-bit masks in this firmware.
  else if op == 0x13 && f == 7 && (imm == 15 || imm == 255) then wr n d (a % (imm + 1))
  else if op == 0x33 && f == 0 && top == 1 then wr n d (a * b)
  else if op == 3 && f == 2 then lw im n (low (a + imm)) d
  else if op == 0x23 && f == 2 then sw n (low (a + sx (top * 32 + d) 12)) b
  else if op == 0x63 && (f == 0 || f == 6 || f == 7) then -- BEQ, BLTU, BGEU
    let off := (x >>> 31) * 4096 + field x 7 1 * 2048 + field x 25 6 * 32 + field x 8 4 * 2
    let take := if f == 0 then a == b else if f == 6 then decide (a < b) else decide (b ≤ a)
    if take then some {s with pc := low (s.pc + sx off 13)} else some n
  else none

def step (im : Image) (s : State) : Option State := do
  guard (s.pc % 2 == 0 && reg s 0 == 0)
  let half ← read im s.pc 2
  if half % 4 == 3 then wide im s (← read im s.pc 4)
  else compressed im s half

inductive Runs (im : Image) : State → State → Nat → Prop where
  | one {s t} : step im s = some t → Runs im s t 1
  | join {a b c n k} : Runs im a b n → Runs im b c k → Runs im a c (n + k)

def start (entry : Nat) : State := ⟨entry, 0, [], []⟩

-- The sensor saves ra followed by eleven initially zero registers.
def stack (entry : Nat) : List (Nat × Nat) :=
  (0x3fcbfffc, entry + 12) :: (List.range 11).map (fun i => (0x3fcbfff8 - i * 4, 0))

def Exec (file : List Nat) (steps : Nat) (total : Word) (writes : Writes) (wait : Nat) : Prop :=
  ∃ entry bytes last,
    loadElf file = some (entry, bytes) ∧
    Runs (image entry bytes) (start entry) last steps ∧
    last.pc = wait ∧ read (image entry bytes) wait 4 = some 0x10500073 ∧
    reg last 8 = total.toNat ∧
    last.loads.reverse = (List.range 36).map (fun i => bufferAddress + 4 * i) ∧
    last.stores.reverse = stack entry ++ writes.map (fun w => (w.1.toNat, w.2.toNat))

-- Insert the untrusted state witnesses and reduction proofs here.

private theorem fetched : Runs (image linkedOrigin linkedSegment) (start linkedOrigin) s815 815 := by
  rw [packed]
  exact joined

/-- The exact file and all data accesses through arrival at WFI. No earlier
    WFI can occur since its opcode has no transition in `wide`. -/
theorem path :
    Exec firmwareBytes 815 observedTotal
      (observed.map (fun w => (0x60000000, w)) ++ endWrites) (pcAt 0x160) :=
  ⟨linkedOrigin, linkedSegment, s815, elf_loaded, fetched, rfl, rfl, rfl, rfl, rfl⟩

theorem boot :
    Exec firmwareBytes 815 (specification (BitVec.ofNat 32 0xfffffffa) fixture).1
      ((specification (BitVec.ofNat 32 0xfffffffa) fixture).2 ++ endWrites) (pcAt 0x160) := by
  have output := (specification_eq 0xfffffffa fixture).trans exact_uart
  rw [output]
  exact path

#print axioms path
#print axioms boot
end Weighted.Loop.Steps

open Lean Weighted.Loop Weighted.Loop.Steps in
run_cmd do
  let env ← getEnv
  for (n, d) in [
      (``fetched, ``packed), (``fetched, ``joined), (``path, ``elf_loaded),
      (``path, ``fetched), (``boot, ``path), (``boot, ``specification_eq),
      (``boot, ``exact_uart)] do
    let some decl := env.find? n | throwError "missing {n}"
    let some body := decl.value? true | throwError "missing proof {n}"
    unless body.getUsedConstants.contains d do
      throwError "missing dependency {n} -> {d}"
  logInfo "Checked RV32IMC step proof dependencies"
