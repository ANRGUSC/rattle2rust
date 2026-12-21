import Init

/- Restricted little-endian RV32IMC transitions for the direct-search failure
   path. Any other instruction or unmodeled access refuses the transition.
   The image is immutable. The only initial data read is the arena cursor.
   Scratch words start unknown and must be stored before any byte is read. -/
namespace ZlibFailure

abbrev Image := Nat → Nat → Option Nat

structure S where
  pc : Nat
  regs : Nat       -- 32 little-endian words, register zero in the low word
  stack : Nat      -- 28 words starting at 0x3fcbd6f0
  valid : Nat      -- one bit per initialized stack word
  uart : Nat       -- base 256 with a leading 1, in store order

def low (x : Nat) := x % 0x100000000
def evenLow (x : Nat) := low x / 2 * 2
def field (x i w : Nat) := (x >>> i) % (1 <<< w)
def sx (x w : Nat) := if x < (1 <<< (w-1)) then x else 0x100000000 - (1 <<< w) + x
-- Bitwise operations on the 32 low bits by structural recursion.
def common (x y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ((field x n 1 * field y n 1) <<< n) + common x y n

def band (x y : Nat) := common x y 32
def bor (x y : Nat) := x + y - band x y

def reg (s : S) (i : Nat) := low (s.regs >>> (32*i))
def put (bank i v : Nat) :=
  let shift := 32*i
  bank - (low (bank >>> shift) <<< shift) + (low v <<< shift)

def wr (s : S) (rd value : Nat) : Option S :=
  if rd == 0 then some s else some { s with regs := put s.regs rd value }

def sw (s : S) (address value : Nat) : Option S :=
  if address == 0x60000000 && value < 256 then
    some {s with uart := s.uart * 256 + value}
  else if 0x3fcbd6f0 ≤ address && address < 0x3fcbd760 && address % 4 == 0 then
    let i := (address - 0x3fcbd6f0) / 4
    some {s with stack := put s.stack i value, valid := if field s.valid i 1 == 1 then s.valid else s.valid + (1 <<< i)}
  else none

def lbu (image : Image) (s : S) (address : Nat) : Option Nat :=
  if 0x3fcbd6f0 ≤ address && address < 0x3fcbd760 then
    let i := address - 0x3fcbd6f0
    if field s.valid (i / 4) 1 == 1 then some (field s.stack (8*i) 8) else none
  else image address 1

def compressed (s : S) (x : Nat) : Option S :=
  let f := field x 13 3
  let q := field x 0 2
  let d := field x 7 5
  let b := field x 2 5
  let u := field x 12 1
  let i := sx (b + 32*u) 6
  let a' := 8 + field x 7 3
  let b' := 8 + field x 2 3
  let n := {s with pc := low (s.pc + 2)}
  let r := reg s
  if q == 0 && f == 0 then
    let off := 16 * field x 11 2 + 64 * field x 7 4 + 4 * field x 6 1 + 8 * field x 5 1
    if off == 0 then none else wr n b' (r 2 + off)
  else if q == 0 && f == 6 then
    let off := 8 * field x 10 3 + 4 * field x 6 1 + 64 * field x 5 1
    sw n (low (r a' + off)) (r b')
  else if q == 1 && f == 0 && d != 0 then wr n d (r d + i)
  else if q == 1 && f == 2 && d != 0 then wr n d i
  else if q == 1 && f == 3 && d != 0 && d != 2 && i != 0 then wr n d (i <<< 12)
  else if q == 1 && f == 4 && field x 10 2 == 2 then wr n a' (band (r a') i)
  else if q == 1 && f == 4 && field x 10 3 == 3 then
    match field x 5 2 with
    | 0 => wr n a' (r a' + 0x100000000 - r b')
    | 2 => wr n a' (bor (r a') (r b'))
    | 3 => wr n a' (band (r a') (r b'))
    | _ => none
  else if q == 1 && (f == 6 || f == 7) then
    let off := 256*u + 8*field x 10 2 + 64*field x 5 2 + 2*field x 3 2 + 32*field x 2 1
    if (r a' == 0) == (f == 6) then some {s with pc := low (s.pc + sx off 9)} else some n
  else if q == 2 && f == 0 && u == 0 && d != 0 then wr n d (r d <<< b)
  else if q == 2 && f == 4 && d != 0 && b == 0 && u == 0 then
    some {s with pc := evenLow (r d)}
  else if q == 2 && f == 4 && d != 0 && b != 0 then
    wr n d (if u == 0 then r b else r d + r b)
  else if q == 2 && f == 6 then
    sw n (low (r 2 + 4 * field x 9 4 + 64 * field x 7 2)) (r b)
  else none

def wide (image : Image) (used : Nat) (s : S) (x : Nat) : Option S :=
  let op := field x 0 7
  let d := field x 7 5
  let f := field x 12 3
  let a := reg s (field x 15 5)
  let b := reg s (field x 20 5)
  let top := x >>> 25
  let imm := sx (x >>> 20) 12
  let next := low (s.pc + 4)
  let n := {s with pc := next}
  if op == 0x37 then wr n d ((x >>> 12) <<< 12)
  else if op == 0x17 then wr n d (s.pc + ((x >>> 12) <<< 12))
  else if op == 0x67 && f == 0 then wr {s with pc := evenLow (a + imm)} d next
  else if op == 0x13 && f == 0 then wr n d (a + imm)
  else if op == 0x13 && f == 1 && top == 0 then wr n d (a <<< imm)
  else if op == 0x13 && f == 5 && top == 0 then wr n d (a >>> imm)
  else if op == 0x33 && f == 0 && top == 0 then wr n d (a + b)
  else if op == 0x33 && f == 0 && top == 32 then wr n d (a + 0x100000000 - b)
  else if op == 0x33 && f == 0 && top == 1 then wr n d (a*b)
  else if op == 0x33 && f == 3 && top == 1 then wr n d ((a*b) >>> 32)
  else if op == 3 && f == 2 && low (a + imm) == 0x3fcac000 then wr n d used
  else if op == 3 && f == 4 then (lbu image s (low (a + imm))).bind (wr n d)
  else if op == 0x63 && (f == 1 || f == 6) then
    let off := (x >>> 31)*4096 + field x 7 1*2048 + field x 25 6*32 + field x 8 4*2
    let taken := if f == 1 then a != b else decide (a < b)
    if taken then some {s with pc := low (s.pc + sx off 13)} else some n
  else none

def step (image : Image) (used : Nat) (s : S) : Option S := do
  guard (s.pc % 2 == 0 && reg s 0 == 0)
  let half ← image s.pc 2
  if half % 4 == 3 then wide image used s (← image s.pc 4)
  else compressed s half

inductive Runs (image : Image) (used : Nat) : S → S → Nat → Prop where
  | one {s t} : step image used s = some t → Runs image used s t 1
  | join {a b c n k} : Runs image used a b n → Runs image used b c k → Runs image used a c (n + k)

end ZlibFailure
