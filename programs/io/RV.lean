import Agreement
import Image

open Lean Image
namespace IOProof

structure Section where
  base : Nat
  bytes : Array Nat
  writable : Bool
deriving FromJson, Inhabited

structure Binary where
  text : Array Nat
  sections : List Section
  setup : Nat
  poll : Nat
  callbacks : Array Nat
  operation : Nat
  attach : Nat
  translated : Nat
  globals : Array (Nat × Nat)
deriving FromJson, Inhabited

def mod32 := 4294967296
def stack := 524288
def port := 196608
def w32 (x : Nat) := x % mod32

-- A sparse write overlay on immutable findSection contents. Unwritten
-- stack bytes are faults. Only the translated program owns port memory.
structure CPU where
  pc : Nat
  regs : Array Nat
  writes : List (Nat × Nat)
  attached : Nat
deriving DecidableEq, BEq, Hashable, Inhabited

def findSection (b : Binary) (addr : Nat) : Option Section :=
  b.sections.find? fun s => s.base ≤ addr && addr < s.base + s.bytes.size

def byte (b : Binary) (rust : Bool) (s : CPU) (addr : Nat) : Option Nat := do
  if let some x := s.writes.lookup addr then return x
  if rust && port ≤ addr && addr < port + 512 then return 0
  let seg ← findSection b addr
  seg.bytes[addr-seg.base]?

def load (b : Binary) (rust : Bool) (s : CPU) (addr size : Nat) : Option Nat := do
  guard (addr % size == 0)
  let mut v := 0
  for i in [:size] do
    let x ← byte b rust s (addr+i)
    v := v + (x <<< (8*i))
  return v

def store (b : Binary) (rust : Bool) (s : CPU) (addr size v : Nat) : Option CPU := do
  guard (addr % size == 0)
  let mut ws := s.writes
  for i in [:size] do
    let a := addr+i
    unless (stack-2048 ≤ a && a < stack) || (rust && port ≤ a && a < port+512) do
      let sec ← findSection b a
      guard (!rust && sec.writable)
    ws := (a,bits v (8*i) 8) :: ws.filter fun e => e.1 != a
  return { s with writes := ws }

def jump (s : CPU) (d next v : Nat) : CPU :=
  { s with pc := w32 next, regs := if d == 0 then s.regs else s.regs.set! d (w32 v) }

def less (a b : Nat) := w32 (a+2147483648) < w32 (b+2147483648)
instance (a b : Nat) : Decidable (less a b) := by unfold less; infer_instance

-- The RV32IM subset used here is determined by the actual paths.
-- Unsupported encodings and unaligned accesses invalidate the check.
def instruction (b : Binary) (rust : Bool) (s : CPU) : Option CPU := do
  let p := s.pc
  guard (p ≥ 65536 && p % 4 == 0)
  let w ← b.text[(p-65536)/4]?
  -- Compilers use MULHU for division by constant 6 in the frequency cycle.
  if w &&& 0xfe00707f == 0x02003033 then
    let x := s.regs[bits w 15 5]!
    let y := s.regs[bits w 20 5]!
    return jump s (bits w 7 5) (p+4) ((x*y) >>> 32)
  let act ← decode w
  let d := bits act.event 0 5
  let x := s.regs[bits act.event 5 5]!
  let k := act.arg
  let y := if act.event ≥ 2097152 then k else s.regs[bits act.event 10 5]!
  let n := p+4
  let a := w32 (x+k)
  let op := bits act.event 15 6
  match op with
  | 0 => return jump s d n (x+y)
  | 1 => return jump s d n (x+mod32-y)
  | 2 => return jump s d n (x <<< (y%32))
  | 3 => return jump s d n (if x < y then 1 else 0)
  | 4 => return jump s d n (if less x y then 1 else 0)
  | 5 => return jump s d n (x ^^^ y)
  | 6 => return jump s d n (x >>> (y%32))
  | 7 => return jump s d n ((x + (if x ≥ 2147483648 then (mod32-1)*mod32 else 0)) >>> (y%32))
  | 8 => return jump s d n (x ||| y)
  | 9 => return jump s d n (x &&& y)
  | 10 => return jump s d n (x*y)
  | 12 => return jump s d n (if y == 0 then mod32-1 else x/y)
  | 14 => return jump s d n (if y == 0 then x else x%y)
  | 16 => return jump s d n (p+k)
  | 17 => return jump s d (p+k) n
  | 18 => return jump s d (a-a%2) n
  | 19 => return jump s 0 (if x == y then p+k else n) 0
  | 20 => return jump s 0 (if x != y then p+k else n) 0
  | 21 => return jump s 0 (if less x y then p+k else n) 0
  | 22 => return jump s 0 (if less x y then n else p+k) 0
  | 23 => return jump s 0 (if x < y then p+k else n) 0
  | 24 => return jump s 0 (if x ≥ y then p+k else n) 0
  | 25 | 26 | 27 | 28 | 29 =>
    let size := #[1,2,4,1,2][op-25]!
    let v ← load b rust s a size
    return jump s d n (if op < 27 then sx v (8*size) else v)
  | 30 | 31 | 32 =>
    let t ← store b rust s a (1 <<< (op-30)) y
    return jump t 0 n 0
  | _ => none

def untilRequest (b : Binary) (rust : Bool) : Nat → CPU → Option CPU
  | 0,_ => none
  | fuel+1,s => do
    if s.pc == 0 || s.pc == b.operation || s.pc == b.attach then return s
    untilRequest b rust fuel (← instruction b rust s)

def enter (b : Binary) (rust : Bool) (event : Nat) (s : CPU) : CPU :=
  let r := (Array.replicate 32 0).set! 2 stack
  let regs := if rust then ((r.set! 10 port).set! 11 (min 2 event)).set! 12 (event-2) else r
  let pc := if rust then b.translated else if event == 0 then b.setup
            else if event == 1 then b.poll else b.callbacks[event-2]!
  ⟨pc,regs,s.writes.filter (fun e => e.1 < stack-2048),s.attached⟩

def start (b : Binary) : Pair CPU := (enter b false 0 default,enter b true 0 default)

def reply (s : CPU) (v : Nat) : CPU :=
  let regs := [1,5,6,7,10,11,12,13,14,15,16,17,28,29,30,31].foldl
    (fun r i => r.set! i 0) s.regs
  { s with regs := regs.set! 10 v, pc := s.regs[1]! }

-- Pack the designated globals in base 2^32, checking that the rest
-- of the translated 128 words are zero at each handler boundary.
def projected (b : Binary) (rust : Bool) (s : CPU) : Option Nat := do
  if rust then
    guard (s.writes.all fun (a,v) => a < port+4*b.globals.size || a ≥ port+512 || v == 0)
  let mut x := 0
  for i in [:b.globals.size] do
    let (a,n) := b.globals[i]!
    let v ← if rust then load b true s (port+4*i) 4 else load b false s a n
    x := mod32*x + v
  return x

def alphabet (code : Nat) : Option (List Nat) :=
  match code with
  | 1000 => some (List.range 32 ++ [4294967295])
  | 1001 | 1002 | 1003 | 1004 | 1005 | 1006 | 1007 | 1008 | 1010 | 1011 | 1012 |
    1013 | 1014 | 1015 | 1016 | 1017 | 1018 | 1019 | 1020 => some [0]
  | 970 | 974 | 975 | 976 | 977 => some [0,1]
  | 980 => some [10,20,40,80,160,240]
  | 981 => some [26,40]
  | 982 => some [10000000,20000000,40000000,80000000]
  | 960 | 961 | 962 | 963 | 964 | 965 | 971 | 972 | 973 | 983 | 984 => some [0]
  | 812 => some [0,1,39,40,41,65535,4294967295]
  | 814 | 822 | 829 | 838 | 844 => some [0,1]
  | 823 | 830 | 833 => some (List.range 256)
  | 836 => some (List.range 7)
  | 839 => some [1]
  | 850 => some (List.range 5)
  | 1 | 2 | 810 | 811 | 813 | 815 | 816 | 820 | 821 | 824 | 825 | 826 | 827 | 828 |
    831 | 832 | 834 | 835 | 837 | 840 | 841 | 842 | 843 | 845 | 846 | 847 | 848 | 849 |
    851 | 852 | 853 | 854 => some [0]
  | _ => none

def observe (b : Binary) (rust : Bool) (initial : CPU) : Option (Stop CPU) := do
  let s ← untilRequest b rust 4096 initial
  if s.pc == 0 then
    guard (s.regs[2]! == stack && s.attached == b.callbacks.size)
    guard ([3,4,8,9,18,19,20,21,22,23,24,25,26,27].all (fun i => s.regs[i]! == 0))
    let x ← projected b rust s
    return ⟨⟨0,x,0,(List.range (1+s.attached)).map (·+1)⟩,fun e => enter b rust e s⟩
  let attach := s.pc == b.attach
  let code := if attach then 813 else s.regs[10]!
  let x := s.regs[if attach then 10 else 11]!
  let y := s.regs[if attach then 11 else 12]!
  if code == 813 then
    let dest ← b.callbacks[s.attached]?
    guard ((rust && !attach) || (!rust && attach && s.regs[12]! == dest))
    return ⟨⟨813,x,y,[0]⟩,reply { s with attached := s.attached+1 }⟩
  -- Device 1002 models nonreturning deep sleep followed by a fresh boot.
  if code == 1002 then
    return ⟨⟨code,x,y,[0]⟩,fun _ => enter b rust 0 default⟩
  -- The two adapters check the C++ function pointer before issuing the
  -- registration. A repeated fade registration enables the same ISR.
  if code == 1008 || code == 1015 then
    guard (b.callbacks.size == (if code == 1008 then 1 else 42))
    return ⟨⟨code,x,y,[0]⟩,reply {s with attached := b.callbacks.size}⟩
  let bt := !rust && (code == 853 || code == 854)
  if bt then
    let str := "ESP32-BT-Slave".toUTF8.data.push 0
    for i in [:str.size] do
      guard ((← byte b false s (x+i)) == str[i]!.toNat)
  let choices ← alphabet code
  return ⟨⟨code,if bt then 0 else x,y,choices⟩,reply s⟩

def verify (b : Binary) (size : Nat) :=
  checked (observe b false) (observe b true) (start b) size

theorem allInteractions (b : Binary) (size : Nat) (h : verify b size = true) (n : Nat) :
    Agree (observe b false) (observe b true) n (start b) :=
  certified _ _ _ size h n

def read (s : String) : Option Binary :=
  (Json.parse s >>= fromJson? : Except String Binary).toOption

#print axioms allInteractions
end IOProof
