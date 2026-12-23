import Meter

/- A bounded byte parser and interactive protocol semantics. This is a model of
   framing and control flow in live.rs, not an extraction of its instructions.
   ProtocolLeaf.lean composes it with the checked arithmetic leaf of the ELF. -/
namespace Energy.Protocol
set_option autoImplicit false

structure Parser where
  bytes : List Nat
  overflow : Bool

def empty : Parser := ⟨[], false⟩

def push (p : Parser) (byte : Nat) : Parser :=
  if p.bytes.length < 24 then {p with bytes := p.bytes ++ [byte]}
  else {p with overflow := true}

def nibble (b : Nat) : Option W :=
  if 48 ≤ b ∧ b ≤ 57 then some (BitVec.ofNat 32 (b - 48))
  else if 97 ≤ b ∧ b ≤ 102 then some (BitVec.ofNat 32 (b - 87))
  else none

def decodeWord : List Nat → W → Option W
  | [], acc => some acc
  | b :: bs, acc => do
      let n ← nibble b
      decodeWord bs (acc * 16 + n)


theorem nibble_accepts (b : Nat) :
    (nibble b).isSome = true ↔ (48 ≤ b ∧ b ≤ 57) ∨ (97 ≤ b ∧ b ≤ 102) := by
  unfold nibble
  by_cases h : 48 ≤ b ∧ b ≤ 57
  · simp [h]
  · by_cases h' : 97 ≤ b ∧ b ≤ 102 <;> simp [h,h']

theorem decodeWord_accepts (bs : List Nat) (acc : W) :
    (decodeWord bs acc).isSome = bs.all (fun b => (nibble b).isSome) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => cases hn : nibble b <;> simp [decodeWord, hn, List.all_cons, ih]

/-- Reference parser of a complete LF-free payload. The three fields are
    independently decoded as big-endian hexadecimal words. -/
def decode (bs : List Nat) : Option Reading :=
  if bs.length = 24 then do
    let l ← decodeWord (bs.take 8) 0
    let r ← decodeWord ((bs.drop 8).take 8) 0
    let t ← decodeWord (bs.drop 16) 0
    return ⟨l,r,t⟩
  else none

def finish (p : Parser) : Option Reading :=
  if p.overflow then none else decode p.bytes

theorem push_bounded (p : Parser) (b : Nat) (h : p.bytes.length ≤ 24) :
    (push p b).bytes.length ≤ 24 := by
  unfold push
  split <;> simp_all <;> omega

theorem fold_bounded (p : Parser) (bs : List Nat) (h : p.bytes.length ≤ 24) :
    (bs.foldl push p).bytes.length ≤ 24 := by
  induction bs generalizing p with
  | nil => exact h
  | cons b bs ih => exact ih _ (push_bounded p b h)

theorem fold_fit (p : Parser) (bs : List Nat)
    (h : p.bytes.length + bs.length ≤ 24) :
    bs.foldl push p = ⟨p.bytes ++ bs, p.overflow⟩ := by
  induction bs generalizing p with
  | nil => cases p; simp
  | cons b bs ih =>
    have hc : p.bytes.length < 24 := by simp at h; omega
    simp only [List.foldl_cons, push, if_pos hc]
    rw [ih]
    · simp [List.append_assoc]
    · simp at h ⊢
      omega

theorem fold_overflow_sticky (p : Parser) (bs : List Nat)
    (h : p.overflow = true) : (bs.foldl push p).overflow = true := by
  induction bs generalizing p with
  | nil => exact h
  | cons b bs ih =>
    apply ih
    unfold push
    split <;> simp_all

theorem fold_overflow (p : Parser) (bs : List Nat)
    (h : p.bytes.length + bs.length > 24) (hp : p.bytes.length ≤ 24) :
    (bs.foldl push p).overflow = true := by
  induction bs generalizing p with
  | nil => simp at h; omega
  | cons b bs ih =>
    by_cases hc : p.bytes.length < 24
    · simp only [List.foldl_cons, push, if_pos hc]
      apply ih
      · simp at h ⊢; omega
      · simp; omega
    · simp only [List.foldl_cons]
      apply fold_overflow_sticky
      simp [push, hc]

/-- Completeness and soundness of capped buffering relative to full-payload
    decoding, including arbitrarily long malformed payloads. -/
theorem complete_frame (bs : List Nat) :
    finish (bs.foldl push empty) = decode bs := by
  by_cases h : bs.length ≤ 24
  · rw [fold_fit empty bs (by simpa [empty] using h)]
    simp [finish, empty]
  · have ho := fold_overflow empty bs (by simp [empty]; omega) (by decide)
    have hn : bs.length ≠ 24 := by omega
    simp [finish, ho, decode, hn]

structure State where
  parser : Parser
  total : D

inductive Reply where
  | err
  | energy (total : D)
deriving DecidableEq

def initial (total : D) : State := ⟨empty,total⟩

def consume (s : State) (b : Nat) : State × Option Reply :=
  if b = 10 then
    match finish s.parser with
    | none => (initial s.total, some .err)
    | some r =>
        let next := step s.total r
        (initial next, some (.energy next))
  else ({s with parser := push s.parser b}, none)

def emitted : Option Reply → List Reply
  | none => []
  | some r => [r]

def run (s : State) : List Nat → State × List Reply
  | [] => (s,[])
  | b :: bs =>
      let q := consume s b
      let rest := run q.1 bs
      (rest.1, emitted q.2 ++ rest.2)

/-- Concatenation of UART byte streams composes even across partial frames. -/
theorem run_append (s : State) (xs ys : List Nat) :
    run s (xs ++ ys) =
      (let a := run s xs
       let b := run a.1 ys
       (b.1,a.2 ++ b.2)) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [List.cons_append, run, ih]
    simp [List.append_assoc]

theorem consume_bounded (s : State) (b : Nat) (h : s.parser.bytes.length ≤ 24) :
    (consume s b).1.parser.bytes.length ≤ 24 := by
  unfold consume
  split
  · split <;> simp [initial, empty]
  · exact push_bounded s.parser b h

theorem stream_bounded (s : State) (bs : List Nat) (h : s.parser.bytes.length ≤ 24) :
    (run s bs).1.parser.bytes.length ≤ 24 := by
  induction bs generalizing s with
  | nil => exact h
  | cons b bs ih => exact ih _ (consume_bounded s b h)

theorem consume_monotonic (s : State) (b : Nat) :
    s.total.toNat ≤ (consume s b).1.total.toNat := by
  unfold consume
  split
  · rename_i h
    cases hr : finish s.parser with
    | none => simp [hr, initial]
    | some r => simpa [hr, initial, step] using monotonic s.total r.left r.right r.millis
  · simp

theorem stream_monotonic (s : State) (bs : List Nat) :
    s.total.toNat ≤ (run s bs).1.total.toNat := by
  induction bs generalizing s with
  | nil => exact Nat.le_refl _
  | cons b bs ih => exact Nat.le_trans (consume_monotonic s b) (ih (consume s b).1)

/-- A partial frame never emits a reply or applies an energy update. -/
theorem feed_payload (s : State) (bs : List Nat) (h : ∀ b ∈ bs, b ≠ 10) :
    run s bs = ({s with parser := bs.foldl push s.parser}, []) := by
  induction bs generalizing s with
  | nil => cases s; rfl
  | cons b bs ih =>
    have hb : b ≠ 10 := h b (by simp)
    have hbs : ∀ b' ∈ bs, b' ≠ 10 := by
      intro b' hb'
      exact h b' (by simp [hb'])
    simp [run, consume, hb, emitted, ih _ hbs]

/-- One full frame causes exactly one reply: a malformed payload cannot
    change the total; a valid payload applies the source step and resets. -/
theorem run_frame (total : D) (payload : List Nat) (h : ∀ b ∈ payload, b ≠ 10) :
    run (initial total) (payload ++ [10]) =
      match decode payload with
      | none => (initial total, [.err])
      | some r => (initial (step total r), [.energy (step total r)]) := by
  rw [run_append, feed_payload (initial total) payload h]
  simp [initial, run, consume, complete_frame, emitted]
  cases decode payload <;> rfl


/-- Extract complete readings without reference to the running energy. -/
def readings (p : Parser) : List Nat → List Reading
  | [] => []
  | b :: bs =>
      if b = 10 then
        match finish p with
        | none => readings empty bs
        | some x => x :: readings empty bs
      else readings (push p b) bs

/-- Exact finite-prefix accumulation on arbitrary input bytes. Unterminated
    and malformed payloads add nothing; numeric-invalid readings have zero
    contribution by the Rattle source contract. -/
theorem stream_exact (s : State) (bs : List Nat) :
    (run s bs).1.total.toNat =
      min limit (s.total.toNat + ((readings s.parser bs).map value).sum) := by
  induction bs generalizing s with
  | nil =>
    have h := s.total.isLt
    simp [run, readings, limit, Nat.min_eq_right (show s.total.toNat ≤ 2^64-1 by omega)]
  | cons b bs ih =>
    simp only [run, ih, readings]
    by_cases hb : b = 10
    · cases hr : finish s.parser with
      | none => simp [consume, hb, hr, initial]
      | some x =>
        simp only [consume, if_pos hb, hr, initial, List.map_cons, List.sum_cons,
          step, source_correct, specification, value]
        rw [min_add, Nat.add_assoc]
    · simp [consume, hb]

-- Truncated and empty frames never produce a valid reading.
example : (run (initial 0) [48,48,10,10]).2 = [.err,.err] := by decide
example : (run (initial 0) [48,48]).2 = [] := by decide
example : decode (List.replicate 25 48) = none := by rfl

#print axioms nibble_accepts
#print axioms decodeWord_accepts
#print axioms complete_frame
#print axioms run_append
#print axioms stream_bounded
#print axioms stream_monotonic
#print axioms feed_payload
#print axioms run_frame
#print axioms stream_exact
end Energy.Protocol
