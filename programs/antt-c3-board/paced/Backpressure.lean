import Std

/-!
Single producer, reliable FIFO, arbitrary interleaving. An observed count
may overestimate current occupancy if bytes drain after the MMIO read.
We model delivery in FIFO order separately from acceptance into the queue.
-/
namespace Backpressure

def capacity : Nat := 128

def txCount (status : Nat) : Nat := (status / 65536) % 1024

theorem extract (hi n lo : Nat) (hn : n < 1024) (hl : lo < 65536) :
    txCount (hi * 67108864 + n * 65536 + lo) = n := by
  unfold txCount
  omega

-- SRLI, ANDI and the fall-through condition of BGEU.
def field (reg : BitVec 32) := (reg >>> 16) &&& (1023 : BitVec 32)

theorem decode (reg : BitVec 32) : (field reg).toNat = txCount reg.toNat := by
  unfold field txCount
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod (reg.toNat / 65536) 10

theorem fallthrough (reg : BitVec 32) :
    (¬ (128 : BitVec 32) ≤ field reg) ↔ txCount reg.toNat < capacity := by
  rw [BitVec.not_le, BitVec.lt_def, decode]
  rfl

structure State where
  delivered : List UInt8
  fifo : List UInt8
  pending : List UInt8

def start (payload : List UInt8) : State := ⟨[], [], payload⟩

def Good (payload : List UInt8) (s : State) : Prop :=
  s.delivered ++ s.fifo ++ s.pending = payload ∧ s.fifo.length ≤ capacity

-- A completed byte still in the queue needs one transition. An unsent
-- byte still needs both acceptance and delivery.
def work (s : State) := s.fifo.length + 2 * s.pending.length

inductive Step : State → State → Prop
  | stall (s : State) : Step s s
  | enqueue (sent q : List UInt8) (b : UInt8) (rest : List UInt8) (status : Nat)
      (fresh : q.length ≤ txCount status) (room : txCount status < capacity) :
      Step ⟨sent, q, b :: rest⟩ ⟨sent, q ++ [b], rest⟩
  | drain (sent q rest : List UInt8) (b : UInt8) :
      Step ⟨sent, b :: q, rest⟩ ⟨sent ++ [b], q, rest⟩

theorem store (sent q : List UInt8) (b : UInt8) (rest : List UInt8) (reg : BitVec 32)
    (fresh : q.length ≤ txCount reg.toNat) (ready : ¬ (128 : BitVec 32) ≤ field reg) :
    Step ⟨sent, q, b :: rest⟩ ⟨sent, q ++ [b], rest⟩ :=
  .enqueue sent q b rest reg.toNat fresh ((fallthrough reg).mp ready)

theorem safe {p s t} (inv : Good p s) (step : Step s t) : Good p t := by
  cases step with
  | stall => exact inv
  | enqueue =>
    simp [Good] at inv ⊢
    exact ⟨inv.1, by omega⟩
  | drain =>
    simp [Good] at inv ⊢
    exact ⟨inv.1, by omega⟩

theorem decreases {s t} (step : Step s t) : t = s ∨ work t + 1 = work s := by
  cases step with
  | stall => exact Or.inl rfl
  | enqueue => right; simp [work]; omega
  | drain => right; simp [work]; omega

variable {r : Nat → State} {p : List UInt8}

theorem all_steps (init : r 0 = start p) (next : ∀ n, Step (r n) (r (n+1))) (n : Nat) :
    Good p (r n) := by
  induction n with
  | zero => simp [init, Good, start]
  | succ n ih => exact safe ih (next n)

theorem monotone (next : ∀ n, Step (r n) (r (n+1))) {i j : Nat} (le : i ≤ j) :
    work (r j) ≤ work (r i) := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    change work (r (j+1)) ≤ work (r i)
    rcases decreases (next j) with h | h
    · rw [h]; exact ih
    · omega

-- Stalls may be arbitrarily long. Liveness requires that neither the
-- producer nor a nonempty queue can be blocked forever as a whole.
def Fair (r : Nat → State) : Prop :=
  ∀ i, work (r i) ≠ 0 → ∃ j ≥ i, r (j+1) ≠ r j

theorem eventual (init : r 0 = start p) (next : ∀ n, Step (r n) (r (n+1))) (fair : Fair r) :
    ∃ n, r n = ⟨p, [], []⟩ := by
  have done : ∀ bound i, work (r i) ≤ bound → ∃ n, work (r n) = 0 := by
    intro bound
    induction bound with
    | zero =>
      intro i h
      exact ⟨i, by omega⟩
    | succ k ih =>
      intro i h
      by_cases hz : work (r i) = 0
      · exact ⟨i, hz⟩
      obtain ⟨j, le, diff⟩ := fair i hz
      have hj := monotone next le
      have hd := (decreases (next j)).resolve_left diff
      exact ih (j+1) (by omega)
  obtain ⟨n, hn⟩ := done _ 0 (Nat.le_refl _)
  have inv := all_steps init next n
  refine ⟨n, ?_⟩
  cases h : r n with
  | mk sent q todo =>
    rw [h] at inv hn
    simp [work] at hn
    have ht : todo = [] := List.length_eq_zero_iff.mp (by omega)
    simp_all [Good]

#print axioms extract
#print axioms decode
#print axioms fallthrough
#print axioms store
#print axioms safe
#print axioms decreases
#print axioms all_steps
#print axioms eventual

end Backpressure
