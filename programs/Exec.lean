import Lean
open Lean
namespace Embedded

inductive Expr where
 | val (n : Nat)
 | localVar (k : Nat)
 | load (idx : Expr)
 | bin (op : String) (a b : Expr)
 | device (op a b : Expr)
 | choose (test yes no : Expr)
deriving FromJson

inductive Cmd where
 | skip | leave | stop
 | seq (p q : Cmd)
 | assign (k : Nat) (rhs : Expr)
 | store (idx rhs : Expr)
 | effect (x : Expr)
 | cond (test : Expr) (yes no : Cmd)
 | cycle (test : Expr) (body : Cmd)
 | scope (body : Cmd)
deriving FromJson

abbrev Row := Array Nat
structure Case where
 name : String
 slots : Nat
 body : Cmd
 trace : Array Row
deriving FromJson

structure Machine where
 mem : Array Nat := Array.replicate 128 0
 reg : Array Nat := #[]
 trace : Array Row := #[]
 pos : Nat := 0
 frames : Array (Array Nat) := #[]
deriving Inhabited

abbrev M := StateT Machine (Except String)
def modulus : Nat := 4294967296
def checked (x : Nat) : M Nat :=
 if x < modulus then pure x else throw "overflow"

def applyOp (op : String) (a b : Nat) : M Nat :=
 match op with
 | "+" => checked (a+b)
 | "-" => if a < b then throw "underflow" else pure (a-b)
 | "*" => checked (a*b)
 | "/" => if b == 0 then throw "division" else pure (a/b)
 | "%" => if b == 0 then throw "remainder" else pure (a%b)
 | "wrapping_add" => pure ((a+b)%modulus)
 | "wrapping_mul" => pure ((a*b)%modulus)
 | "wrapping_sub" => pure ((a+modulus-b)%modulus)
 | "min" => pure (min a b)
 | "<<" => if b >= 32 then throw "shift" else pure ((a <<< b)%modulus)
 | ">>" => if b >= 32 then throw "shift" else pure (a >>> b)
 | "&" => pure (a &&& b)
 | "|" => pure (a ||| b)
 | "==" => pure (if a == b then 1 else 0)
 | "!=" => pure (if a != b then 1 else 0)
 | "<" => pure (if a < b then 1 else 0)
 | ">" => pure (if a > b then 1 else 0)
 | "<=" => pure (if a <= b then 1 else 0)
 | ">=" => pure (if a >= b then 1 else 0)
 | "&&" | "||" => pure b
 | _ => throw ("operator " ++ op)

def call (op a b : Nat) : M Nat := do
 let s ← get
 let some row := s.trace[s.pos]? | throw "extra call"
 unless op != 0 && row.size == 4 && row[0]! == op && row[1]! == a && row[2]! == b do
   throw s!"mismatch at {s.pos} {op},{a},{b} vs {row}"
 set {s with pos := s.pos + 1}
 checked row[3]!

def eval : Expr → M Nat
 | .val n => checked n
 | .localVar k => do
   let some x := (← get).reg[k]? | throw "register"
   pure x
 | .load idx => do
   let i ← eval idx
   let some x := (← get).mem[i]? | throw "load"
   pure x
 | .choose t a b => do if (← eval t) != 0 then eval a else eval b
 | .bin op a b => do
   let v ← eval a
   if op == "&&" && v == 0 then return 0
   if op == "||" && v != 0 then return 1
   applyOp op v (← eval b)
 | .device op a b => do
   let n ← eval op
   let x ← eval a
   call n x (← eval b)

inductive Flow where
 | next | leave | stop
deriving BEq, Repr

def assign (k : Nat) (rhs : Expr) : M Flow := do
 let v ← eval rhs
 let s ← get
 if k >= s.reg.size then throw "assign"
 set {s with reg := s.reg.set! k v}
 return .next

def store (idx rhs : Expr) : M Flow := do
 let v ← eval rhs
 let i ← eval idx
 let s ← get
 if i >= s.mem.size then throw "store"
 set {s with mem := s.mem.set! i v}
 return .next

-- Fuel bounds recursion depth, including iterations of each loop.
def execute : Nat → Cmd → M Flow
 | 0, _ => throw "fuel"
 | _+1, .skip => pure .next
 | _+1, .leave => pure .leave
 | _+1, .stop => pure .stop
 | _+1, .assign k x => assign k x
 | _+1, .store i x => store i x
 | _+1, .effect x => do discard (eval x); pure .next
 | n+1, .scope p => do
   let f ← execute n p
   if f == .stop then throw "break escaped"
   return .next
 | n+1, .seq p q => do
   match ← execute n p with
   | .next => execute n q
   | f => pure f
 | n+1, .cond t a b => do
   if (← eval t) != 0 then execute n a else execute n b
 | n+1, .cycle t p => do
   if (← eval t) == 0 then return .next
   match ← execute n p with
   | .next => execute n (.cycle t p)
   | .stop => pure .next
   | .leave => pure .leave

def replay (c : Case) (run : Cmd → M Flow) : Except String Machine := do
 let mut s : Machine := {trace := c.trace}
 for _ in [:c.trace.size] do
   if s.pos == c.trace.size then break
   let row := c.trace[s.pos]!
   unless row.size == 4 && row[0]! == 0 && c.slots >= 2 do throw s!"missing call at {s.pos}"
   let reg := #[row[1]!, row[2]!] ++ Array.replicate (c.slots-2) 0
   let mem := if row[1]! == 0 then Array.replicate 128 0 else s.mem
   let (f,r) ← run c.body {s with reg,mem,pos := s.pos+1}
   if f == .stop then throw "invalid break"
   s := {r with frames := s.frames.push r.mem}
 if s.pos != c.trace.size || s.pos == 0 then throw "incomplete"
 return s
end Embedded
