import Open
open OpenApp

namespace QueueModel
abbrev Bytes := List Nat

structure Device where
  uart : Bytes
  fifo : List Bytes := []
  sent : List Bytes := []
  received : List Bytes := []
  echoes : List Bytes := []
  blocked : Nat := 0
  idle : Bool := false
  peak : Nat := 0
deriving Inhabited

inductive Change where
  | same
  | read
  | wait
  | idle
  | send (data : Bytes)
  | receive
  | echo (data : Bytes)

-- The consumer may be preempted between its receive and the print call.
def Safe (d : Device) : Prop :=
  d.fifo.length ≤ 10 ∧ d.sent = d.received ++ d.fifo

def update (d : Device) : Change → Device
  | .same => d
  | .read => {d with uart := d.uart.drop 1}
  | .wait => {d with blocked := d.blocked+1}
  | .idle => {d with idle := true}
  | .echo msg => {d with echoes := d.echoes ++ [msg]}
  | .send msg =>
    if d.fifo.length < 10 then
      {d with fifo := d.fifo ++ [msg], sent := d.sent ++ [msg],
              peak := max d.peak (d.fifo.length+1)}
    else d
  | .receive =>
    match d.fifo with
    | [] => d
    | m::ms => {d with received := d.received ++ [m], fifo := ms}

theorem updateSafe (d : Device) (h : Safe d) (e : Change) : Safe (update d e) := by
  obtain ⟨bound, eq⟩ := h
  cases e <;> simp only [Safe,update]
  case send =>
    split
    · simp [eq]
      omega
    · exact ⟨bound,eq⟩
  case receive =>
    split
    · exact ⟨bound,eq⟩
    · rename_i x xs hx
      simp [hx] at eq bound
      simp [eq]
      omega
  all_goals exact ⟨bound,eq⟩

-- The host supplies concrete register and RAM effects, but all FIFO mutations
-- go through update. This applies even to services that suspend the caller.
structure Reply where
  threads : Array (Array Nat)
  mem : Array Nat
  change : Change

abbrev ABI := Nat → String → World Device → Except String Reply

def service (abi : ABI) : Service Device Unit := fun _ id name s => do
  let r ← abi id name s
  return ⟨r.threads,r.mem,update s.device r.change⟩

theorem tickSafe (a : App) (cpu : Core) (abi : ABI) (id : Nat)
    (s t : World Device) (h : Safe s.device)
    (ok : tick a cpu (service abi) () id s = .ok t) : Safe t.device := by
  simp only [tick,service,Bind.bind,Except.bind,Pure.pure,Except.pure,
    throw,MonadExceptOf.throw,Except.error] at ok
  repeat' first | split at ok | contradiction
  all_goals injection ok; subst t; first | exact h | exact updateSafe _ h _

theorem historySafe (a : App) (left right : Core) (abi : ABI)
    (switch : Mode Device Unit) (pick : Schedule Device Unit)
    (obs : World Device → O) (xs : List Unit) (s t : World Device)
    (h : Safe s.device) (ys : List O)
    (ok : history a left right switch (service abi) pick obs xs s = (ys, .ok t)) :
    Safe t.device := by
  induction xs generalizing s ys with
  | nil => simp [history] at ok; rw [← ok.2]; exact h
  | cons i xs ih =>
    cases i
    rw [history] at ok
    split at ok
    · simp at ok
    · rename_i u hu
      cases hh : history a left right switch (service abi) pick obs xs u with
      | mk zs r =>
        simp [hh] at ok
        rw [ok.2] at hh
        exact ih u (tickSafe _ _ _ _ _ u h hu) zs hh

#print axioms historySafe
end QueueModel
