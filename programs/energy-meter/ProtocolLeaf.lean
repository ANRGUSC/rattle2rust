import Elf
import Protocol

namespace Energy.Protocol
set_option autoImplicit false

/-- Exact ELF leaf characterization, independent of the modeled byte parser. -/
theorem installed_eq (t : D) (x : Reading) (y : D) :
    installed file codeAddress (lowWord t) (highWord t) x.left x.right x.millis y ↔
      y = step t x := by
  rw [linked_energy, joinWords, ← source_correct]
  exact ⟨BitVec.eq_of_toNat_eq, fun h => congrArg BitVec.toNat h⟩

/-- At the loop boundary the parser and reporting transitions are modeled.
    Every accepted hexadecimal frame requires the actual ELF arithmetic
    function to execute according to the linked instruction semantics. -/
def ByteStep (s : State) (b : Nat) (result : State × Option Reply) : Prop :=
  if b = 10 then
    match finish s.parser with
    | none => result = (initial s.total, some .err)
    | some x => ∃ y, installed file codeAddress (lowWord s.total) (highWord s.total)
        x.left x.right x.millis y ∧ result = (initial y, some (.energy y))
  else result = ({s with parser := push s.parser b}, none)

theorem byte_iff (s : State) (b : Nat) (result : State × Option Reply) :
    ByteStep s b result ↔ result = consume s b := by
  unfold ByteStep consume
  split
  · cases h : finish s.parser <;> simp [h, installed_eq]
  · rfl

/-- A finite execution with one machine-level arithmetic obligation at each
    completed well-formed frame, even when the numeric bounds reject it. -/
def Executes : State → List Nat → State × List Reply → Prop
  | s, [], result => result = (s,[])
  | s, b :: bs, result => ∃ (q : State × Option Reply) (rest : State × List Reply),
      ByteStep s b q ∧ Executes q.1 bs rest ∧ result = (rest.1,emitted q.2 ++ rest.2)

theorem certified_stream (s : State) (bs : List Nat) (result : State × List Reply) :
    Executes s bs result ↔ result = run s bs := by
  induction bs generalizing s result with
  | nil => rfl
  | cons b bs ih =>
    simp only [Executes]
    constructor
    · rintro ⟨q, rest, hq, hr, heq⟩
      have hq' := (byte_iff s b q).mp hq
      have hr' := (ih q.1 rest).mp hr
      rw [hr', hq'] at heq
      simpa [run] using heq
    · intro heq
      refine ⟨consume s b, run (consume s b).1 bs, ?_, ?_, ?_⟩
      · exact (byte_iff _ _ _).mpr rfl
      · exact (ih _ _).mpr rfl
      · simpa [run] using heq

theorem certified_monotonic (s : State) (bs : List Nat) (result : State × List Reply)
    (h : Executes s bs result) : s.total.toNat ≤ result.1.total.toNat := by
  rw [(certified_stream s bs result).mp h]
  exact stream_monotonic s bs

theorem certified_bounded (s : State) (bs : List Nat) (result : State × List Reply)
    (h : Executes s bs result) (hs : s.parser.bytes.length ≤ 24) :
    result.1.parser.bytes.length ≤ 24 := by
  rw [(certified_stream s bs result).mp h]
  exact stream_bounded s bs hs

theorem certified_exact (s : State) (bs : List Nat) (result : State × List Reply)
    (h : Executes s bs result) :
    result.1.total.toNat =
      min limit (s.total.toNat + ((readings s.parser bs).map value).sum) := by
  rw [(certified_stream s bs result).mp h]
  exact stream_exact s bs

#print axioms certified_exact
#print axioms installed_eq
#print axioms byte_iff
#print axioms certified_stream
#print axioms certified_monotonic
#print axioms certified_bounded
end Energy.Protocol
