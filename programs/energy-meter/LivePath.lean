-- The driver step_proof.py fills one marked gap with numeric witnesses,
-- one kernel reduction per instruction, and a balanced composition.
import Elf

/- Single-instruction semantics for the sensor's RV32IMC subset. The only
   memory includes immutable IRAM and written stack words. UART
   status and FIFO reads consume an explicit device response sequence.
   Unsupported instructions, addresses, and WFI have no successor. -/
namespace Energy.LivePath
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
  responses : List Nat
  received : List Nat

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
  let n := {s with loads := p :: s.loads}
  if p == 0x60000000 || p == 0x6000001c then
    let v :: vs := s.responses | none
    guard (v < 2^32 ∧ (p = 0x60000000 → v < 256))
    let n := {n with responses := vs, received := if p == 0x60000000 then v :: s.received else s.received}
    wr n d v
  else if 0x3fcbff80 ≤ p && p < 0x3fcc0000 then
    let (_,v) ← s.stores.find? (fun pair => pair.1 == p)
    wr n d v
  else
    let word ← read im p 4
    wr n d word

def sw (s : State) (p v : Nat) : Option State :=
  if p == 0x60000000 || (0x3fcbff80 ≤ p && p < 0x3fcc0000 && p % 4 == 0) then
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
  else if q == 1 && f == 3 && d != 0 && d != 2 then wr n d (i <<< 12) -- C.LUI
  else if q == 1 && f == 4 && field x 10 3 == 3 && field x 5 2 == 3 then
    wr n a' (r a' &&& r b') -- C.AND
  else if q == 1 && f == 4 && field x 10 3 == 3 && field x 5 2 == 2 then
    wr n a' (r a' ||| r b') -- C.OR
  else if q == 1 && f == 4 && field x 10 2 == 2 then wr n a' (r a' &&& i) -- C.ANDI
  else if q == 1 && f == 4 && field x 10 3 == 0 then wr n a' (r a' >>> b) -- C.SRLI
  else if q == 1 && f == 5 then -- C.J
    let off := hi * 2048 + 1024 * field x 8 1 + 256 * field x 9 2 +
               128 * field x 6 1 + 64 * field x 7 1 + 32 * field x 2 1 +
               16 * field x 11 1 + 2 * field x 3 3
    some {s with pc := low (s.pc + sx off 12)}
  else if q == 1 && (f == 6 || f == 7) then -- C.BEQZ, C.BNEZ
    let off := hi*256 + field x 5 2*64 + field x 2 1*32 + field x 10 2*8 + field x 3 2*2
    let take := if f == 6 then r a' == 0 else r a' != 0
    if take then some {s with pc := low (s.pc+sx off 9)} else some n
  else if q == 2 && f == 0 && hi == 0 && d != 0 then wr n d (r d <<< b) -- C.SLLI
  else if q == 2 && f == 2 && d != 0 then -- C.LWSP
    lw im n (low (r 2 + hi*32 + field x 4 3*4 + field x 2 2*64)) d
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
  else if op == 0x13 && f == 7 then wr n d (a &&& imm)
  else if op == 0x33 && f == 0 && top == 1 then wr n d (a * b)
  else if op == 0x33 && f == 0 && top == 0 then wr n d (a + b)
  else if op == 0x33 && f == 0 && top == 32 then wr n d (a + 0x100000000 - b)
  else if op == 0x33 && f == 3 && top == 0 then wr n d (if a < b then 1 else 0)
  else if op == 0x33 && f == 6 && top == 0 then wr n d (a ||| b)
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

def start (entry : Nat) (io : List Nat) : State := ⟨entry,0,[],[],io,[]⟩

def loadImage (bytes : List Nat) : Option Image := do
  let _ ← selectCode bytes codeAddress
  let u := readLE bytes
  let ph := u 28 4
  let off := u (ph+4) 4
  let entry := u (ph+8) 4
  let size := u (ph+16) 4
  return image entry ((bytes.drop off).take size)

def hexDigit (n : Nat) : Nat := if n < 10 then 48+n else 87+n
def line (v : D) : List Nat :=
  [69,78,69,82,71,89,32] ++
  (List.range 16).map (fun i => hexDigit ((v.toNat / 16^(15-i))%16)) ++ [10]

def serial (start : D) (ss : List Reading) : List Nat :=
  ((ss.scanl Energy.step start).drop 1).flatMap line ++ [69,78,68,10]

-- Insert live witnesses here.

def receivedBytes : List Nat :=
  ("000000010000000200000005\nbad\n000000030000000400000009\n".toUTF8.data.toList.map UInt8.toNat)

def responseBytes : List Nat :=
  "READY\n".toUTF8.data.toList.map UInt8.toNat ++
    line (sourceStep 0 1 2 5) ++
    "ERR\n".toUTF8.data.toList.map UInt8.toNat ++
    line (sourceStep (sourceStep 0 1 2 5) 3 4 9)

def EnvironmentPath (bytes : List Nat) (count : Nat) (io : List Nat) : Prop :=
  ∃ im last,
    loadImage bytes = some im ∧
    Runs im (start im.origin io) last count ∧
    last.responses = [] ∧
    last.received.reverse = receivedBytes ∧
    (last.stores.reverse.filter (fun w => w.1 == 0x60000000)).map Prod.snd = responseBytes

theorem live_path : EnvironmentPath file COUNT deviceResponses :=
  ⟨memory, finalState, loadedImage, path, rfl, rfl, rfl⟩

theorem certified :
  parse source = some sourceStep ∧ source.toUTF8 = recognized.toUTF8 ∧
  (∀ t xs result, StreamExec t xs result ↔
    result.toNat = min limit (t.toNat + (xs.map value).sum)) ∧
  EnvironmentPath file COUNT deviceResponses :=
  ⟨parsed, exact_source, stream_energy, live_path⟩

#print axioms loadedImage
#print axioms path
#print axioms live_path
#print axioms certified
end Energy.LivePath
