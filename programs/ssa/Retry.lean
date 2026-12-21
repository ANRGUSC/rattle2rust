import RV

/- Native and translated setup for SerialToSerialBTM. Cut execution at the
   service boundary. Private operations on the translated side are silent. -/
namespace Retry
open Lean IOProof

structure Model where
  native : Binary
  port : Binary
  symbols : Array Nat
  widths : Array (List Nat)
  deriving FromJson, Inhabited

structure State where
  cpu : CPU
  frame : Nat := 3145728
  deriving DecidableEq, BEq, Hashable, Inhabited

def start (m : Model) : Pair State :=
  (⟨enter m.native false 0 default,3145728⟩,⟨enter m.port true 1 default,3145728⟩)

-- Locals have a fixed bijection for these two distinct stack strings.
def rename (id j x : Nat) : Nat :=
  if (id == 22 || id == 18) && j == 0 || (id == 21 || id == 24) && j == 1 then
    if x == stack-40 then 3145728 else if x == stack-56 then 3145744 else x
  else x

def observeCall (m : Model) (side : Bool) (s : State) (id : Nat) (xs : List Nat) :
    Option (Stop State) := do
  guard ([18,20,21,22,24,25,26,27,28,37,38].contains id)
  let widths ← m.widths[id]?
  guard (widths.length == xs.length && xs.length ≤ 8)
  let mut packed := 0
  for (x,w) in xs.zip widths, j in [:xs.length] do
    let word := if side then x else rename id j x
    packed := packed * mod32 + word % (2^w)
  let alphabet := if [18,22].contains id then [0] else [0,1]
  return ⟨⟨id, xs.length, packed, alphabet⟩,fun v => {s with cpu := reply s.cpu v}⟩

def step (m : Model) (side : Bool) : Nat → List Nat → State → Option (Stop State)
  | 0, _, _ => none
  | fuel+1, args, s => do
    let b := if side then m.port else m.native
    let c ← untilRequest b side 500 s.cpu
    if c.pc == 0 then
      guard (args.isEmpty && s.frame == 3145728 && c.regs[2]! == stack)
      guard ([3,4,8,9,18,19,20,21,22,23,24,25,26,27].all (fun i => c.regs[i]! == 0))
      return ⟨⟨0,0,0,[0]⟩,fun _ => {s with cpu := c}⟩
    if !side then
      guard (c.pc == b.attach && args.isEmpty)
      let id := c.regs[5]!
      let widths ← m.widths[id]?
      let xs := (List.range widths.length).map (fun i => c.regs[10+i]!)
      return ← observeCall m false {s with cpu := c} id xs
    guard (c.pc == b.operation)
    let cmd := c.regs[10]!
    let x := c.regs[11]!
    let y := c.regs[12]!
    let next := fun val => {s with cpu := reply c val}
    match cmd with
    | 1 => step m true fuel args (next (← m.symbols[x]?))
    | 2 =>
      guard (x == 16 && y == 4 && s.frame < 3145760)
      step m true fuel args {next s.frame with frame := s.frame + 16}
    | 3 => step m true fuel args (next s.frame)
    | 4 =>
      guard (x == 3145728 && s.frame == 3145760)
      step m true fuel args {next 0 with frame := x}
    | 6 =>
      guard (x == args.length && x < 8)
      step m true fuel (args ++ [y]) (next 0)
    | 7 =>
      guard (args.length == y)
      observeCall m true {s with cpu := c} x args
    | 8 =>
      guard (y == 1 || y == 4)
      step m true fuel args (next (← load b true c x y))
    | _ => none

def observe (m : Model) (side : Bool) := step m side 50 []

def loadModel (raw : String) : Model :=
  ((Json.parse raw >>= fromJson? : Except String Model).toOption).getD default

def verify (m : Model) (n : Nat) := checked (observe m false) (observe m true) (start m) n

theorem agreement (m : Model) (n : Nat) (h : verify m n = true) (k : Nat) :
    Agree (observe m false) (observe m true) k (start m) :=
  certified _ _ _ n h k

-- Always answer zero. Returns have a distinct observation, so a return
-- cannot satisfy the print/poll cycle predicate below.
def zero (m : Model) (p : Pair State) : Option (Request × Pair State) := do
  let a ← observe m false p.1
  let b ← observe m true p.2
  guard (a.request == b.request && a.request.replies.contains 0)
  return (a.request,(a.resume 0, b.resume 0))

def offline (m : Model) : Nat → Option (Pair State)
  | 0 => some (start m)
  | n+1 => do
    let p ← offline m n
    return (← zero m p).2

def recurring (m : Model) (p : Option (Pair State)) : Bool :=
  match p with
  | none => false
  | some w => match zero m w with
    | none => false
    | some (a,q) => match zero m q with
      | none => false
      | some (b,v) =>
        a.code == 25 && b.code == 26 && b.x == 2 && b.y % mod32 == 10000 && decide (v = w)

-- The entire machine pair repeats. Consequently every future response
-- sequence, including the first successful connection, starts in the
-- identical state regardless of the number of prior failed queries.
theorem periodic (m : Model) (base : Nat)
    (h : recurring m (offline m base) = true) (n : Nat) :
    offline m (base+2*n) = offline m base := by
  have twice : offline m (base+2) = offline m base := by
    simp only [offline]
    cases hs : offline m base with
    | none => rfl
    | some p =>
      rw [hs] at h
      unfold recurring at h
      cases hu : zero m p with
      | none => simp [hu] at h
      | some u =>
        cases hv : zero m u.2 with
        | none => simp [hu,hv] at h
        | some v =>
          simp [hu,hv] at h
          simp [hu,hv,h]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    simp only [offline] at twice ⊢
    rw [ih]
    exact twice

theorem repeat_cycle (m : Model) (base : Nat)
    (h : recurring m (offline m base) = true) (n : Nat) :
    recurring m (offline m (base+2*n)) = true := by
  rw [periodic m base h n]
  exact h

-- Require both RV32 executions to present the same request and allow the
-- selected reply. A terminal cut (code 0) cannot be answered as a service.
def answer (m : Model) (p : Pair State) (v : Nat) : Option (Request × Pair State) := do
  let a ← observe m false p.1
  let b ← observe m true p.2
  guard (a.request == b.request && a.request.code != 0 && a.request.replies.contains v)
  return (a.request,(a.resume v,b.resume v))

def connect (m : Model) (p : Option (Pair State)) : Option (Pair State) := do
  let (print,q) ← answer m (← p) 0
  guard (print.code == 25)
  let (query,t) ← answer m q 1
  guard (query.code == 26 && query.x == 2 && query.y % mod32 == 10000)
  return t

-- A successful result contains every request after connection, followed by a
-- simultaneous setup return. Early returns, unmatched calls and timeouts fail.
def toReturn (m : Model) : List Nat → Pair State → Option (List Request)
  | [], p => do
    let a ← observe m false p.1
    let b ← observe m true p.2
    guard (a.request == b.request && a.request.code == 0)
    return [a.request]
  | v::vs, p => do
    let (req,q) ← answer m p v
    return req :: (← toReturn m vs q)

def connectedTrace (m : Model) (base : Nat) (tail : List Nat) : Option (List Request) :=
  connect m (offline m base) >>= toReturn m tail

theorem late_connect (m : Model) (base : Nat)
    (h : recurring m (offline m base) = true) (n : Nat) :
    connect m (offline m (base+2*n)) = connect m (offline m base) := by
  rw [periodic m base h n]

theorem late_return (m : Model) (base : Nat)
    (h : recurring m (offline m base) = true) (n : Nat) (tail : List Nat) :
    connectedTrace m (base+2*n) tail = connectedTrace m base tail := by
  unfold connectedTrace
  rw [late_connect m base h n]

#print axioms periodic
#print axioms late_return
end Retry
