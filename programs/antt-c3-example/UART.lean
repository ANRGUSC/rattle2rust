import Machine
import LoopImage

namespace Weighted

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

-- A structured straight-line certificate for the UART part of firmware_main.
-- Offsets below are relative to the ELF load base, 0x40380000. Re-encode
-- every instruction, including both arms of each branch, into the linked image.
namespace Print
def half (i : Nat) := [i % 256, (i / 256) % 256]
def full (i : Nat) := half i ++ half (i / 65536)
def imm (d a f k : Nat) :=
  full (0x13 + d * 128 + f * 4096 + a * 32768 + k * 1048576)
def btype (f a b n : Nat) :=
  full (0x63 + ((n >>> 11) % 2) * 128 + ((n >>> 1) % 16) * 256 +
        f * 4096 + a * 32768 + b * 1048576 +
        ((n >>> 5) % 64) * 33554432 + ((n >>> 12) % 2) * 2147483648)
def jump (n : Nat) :=
  half (0xa001 + ((n >>> 11) % 2) * 4096 + ((n >>> 4) % 2) * 2048 +
        ((n >>> 8) % 4) * 512 + ((n >>> 10) % 2) * 256 +
        ((n >>> 6) % 2) * 128 + ((n >>> 7) % 2) * 64 +
        ((n >>> 1) % 8) * 8 + ((n >>> 5) % 2) * 4)

inductive Step where
  | sw (s : Nat)
  | shl (k : Nat)
  | shr (k : Nat)
  | cshr (d : Nat)
  | mask (n : Nat)
  | digit (src limit : Nat)
  | last
  | inc

def bytes : Step → List Nat
  | .sw s => full (0x2023 + 25 * 32768 + s * 1048576)
  | .shl k => imm (if k == 24 then 10 else 11) 8 1 k
  | .shr k => imm 11 10 5 k
  | .cshr d => half (0x8001 + (d - 8) * 128 + 28 * 4)
  | .mask n => imm 11 8 7 n
  -- BLTU x11,limit,+10. The two ADDI paths rejoin at pc+14
  -- via C.J +6 at pc+8 or fallthrough at pc+10.
  | .digit src limit => btype 6 11 limit 10 ++ imm 10 src 0 87 ++
      jump 6 ++ imm 10 src 0 48
  -- At 0x14e BGEU x11,x23 branches back to the alphabetic case
  -- at 0x5c, else ADDI and C.J from 0x156 to the shared SW at 0x60.
  | .last => btype 7 11 23 (8192 + 0x5c - 0x14e) ++ imm 10 11 0 48 ++
      jump (4096 + 0x60 - 0x156)
  | .inc => half (0x0001 + 9 * 128 + 12 * 4)

def introBytes : List Step :=
  [.sw 18, .sw 19, .sw 20, .sw 21, .shr 29, .cshr 10, .digit 10 22]
def middle (k : Nat) : List Step := [.shl k, .cshr 11, .sw 10, .digit 11 23]
def suffix : List Step :=
  [.sw 10, .mask 255, .shl 24, .cshr 10, .digit 10 24, .mask 15, .sw 10, .last]
def body := introBytes ++ [4, 8, 12, 16, 20].flatMap middle ++ suffix
def finish : List Step := [.sw 10, .inc, .sw 23]

abbrev image : Prop :=
  (mainCode.drop (0x8e - 0x12)).take (0x158 - 0x8e) = body.flatMap bytes ∧
  (mainCode.drop (0x5c - 0x12)).take (0x6a - 0x5c) =
    imm 10 11 0 87 ++ finish.flatMap bytes ∧
  ((introBytes ++ [4, 8, 12, 16, 20].flatMap middle ++ suffix.dropLast).flatMap bytes).length
    = 0x14e - 0x8e

abbrev State := Registers × List (Word × Word)
def step (s : State) (op : Step) : State :=
  let r := s.1
  let write := fun d v => (put r d v, s.2)
  match op with
  | .sw i => (r, s.2 ++ [(r 25, r i)])
  | .shl k => write (if k == 24 then 10 else 11) (r 8 <<< k)
  | .shr k => write 11 (r 10 >>> k)
  | .cshr d => write d (r d >>> 28)
  | .mask n => write 11 (r 8 &&& BitVec.ofNat 32 n)
  | .digit src limit =>
    write 10 (if r 11 < r limit then r src + 48 else r src + 87)
  | .last => write 10 (if r 11 ≥ r 23 then r 11 + 87 else r 11 + 48)
  | .inc => write 9 (r 9 + 12)

def execute (r : Registers) : State := (body ++ finish).foldl step (r, [])
end Print

open Print

theorem uart_bytes : Print.image := by
  unfold Print.image
  decide

def uartOutput (r : Registers) := (Print.execute r).2

def uartRun (r : Registers) : Option Registers :=
  if Print.image then some (Print.execute r).1 else none

def uartConstants (r : Registers) : Prop :=
  r 18 = 83 ∧ r 19 = 85 ∧ r 20 = 77 ∧ r 21 = 32 ∧ r 22 = 5 ∧
  r 23 = 10 ∧ r 24 = 160 ∧ r 25 = 0x60000000

theorem uart_execution (r : Registers) (_uart : r 25 = 0x60000000) :
    ∃ f, uartRun r = some f ∧ f 8 = r 8 ∧ f 9 = r 9 + 12 ∧ f 25 = r 25 ∧ f 26 = r 26 := by
  refine ⟨(Print.execute r).1, ?_, rfl, rfl, rfl, rfl⟩
  rw [uartRun, ite_eq_left uart_bytes]

theorem uart_preserves (r f : Registers) (ok : uartConstants r) (h : uartRun r = some f) :
    uartConstants f := by
  rw [uartRun, ite_eq_left uart_bytes] at h
  rw [← Option.some.inj h]
  exact ok

theorem uart_stores (r : Registers) : (uartOutput r).map Prod.fst = List.replicate 13 (r 25) := by
  rfl

def hexDigit (v : Word) (off : Nat) : Word :=
  let n := BitVec.ofNat 32 ((v.toNat / 2^off) % 16)
  if n < 10 then n + 48 else n + 87

def uartLine (v : Word) : List Word :=
  [83, 85, 77, 32, hexDigit v 28, hexDigit v 24, hexDigit v 20, hexDigit v 16,
   hexDigit v 12, hexDigit v 8, hexDigit v 4, hexDigit v 0, 10]

private def shifted (v : Word) (k : Nat) : Word := (v <<< k) >>> 28
private def choose (test threshold digit : Word) :=
  if test < threshold then digit + 48 else digit + 87
private def mid (v threshold : Word) (k : Nat) :=
  choose (shifted v k) threshold (shifted v k)

-- Project the compiled instruction schedule before doing any bit arithmetic.
-- The high digit tests five and the penultimate digit tests 160.
private theorem rawLine (r : Registers) :
    uartOutput r =
      [r 18, r 19, r 20, r 21,
       choose (r 10 >>> 29) (r 22) (r 10 >>> 28),
       mid (r 8) (r 23) 4, mid (r 8) (r 23) 8, mid (r 8) (r 23) 12,
       mid (r 8) (r 23) 16, mid (r 8) (r 23) 20,
       choose (r 8 &&& 255) (r 24) (shifted (r 8) 24),
       if r 8 &&& 15 ≥ r 23 then (r 8 &&& 15) + 87 else (r 8 &&& 15) + 48,
       r 23].map (fun x => (r 25, x)) := by
  rfl

private theorem digits (v : Word) :
    choose (v >>> 29) 5 (v >>> 28) = hexDigit v 28 ∧
    mid v 10 4 = hexDigit v 24 ∧ mid v 10 8 = hexDigit v 20 ∧
    mid v 10 12 = hexDigit v 16 ∧ mid v 10 16 = hexDigit v 12 ∧
    mid v 10 20 = hexDigit v 8 ∧
    choose (v &&& 255) 160 (shifted v 24) = hexDigit v 4 ∧
    (if v &&& 15 ≥ 10 then (v &&& 15) + 87 else (v &&& 15) + 48) = hexDigit v 0 := by
  have m4 (x : Word) : (x &&& 15).toNat = x.toNat % 16 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  have m8 (x : Word) : (x &&& 255).toNat = x.toNat % 256 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8
  have bound := v.isLt
  unfold mid choose shifted hexDigit
  repeat' apply And.intro
  all_goals
    dsimp only
    split <;> split <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [ge_iff_le, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add,
        m4, m8, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at * <;>
      simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat] at * <;> omega

theorem uart_line (r : Registers) (ok : uartConstants r) (start : r 10 = r 8) :
    uartOutput r = (uartLine (r 8)).map (fun w => (0x60000000, w)) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := ok
  obtain ⟨u,v,w,x,y,z,i,j⟩ := digits (r 8)
  rw [rawLine, start, a, b, c, d, e, f, g, h, u, v, w, x, y, z, i, j]
  rfl

#print axioms uart_bytes
#print axioms uart_execution
#print axioms uart_preserves
#print axioms uart_stores
#print axioms uart_line
end Weighted
