import RetrySearch
/-! Standalone RV32IM regression for the retry protocol. The two short
programs below are test inputs, distinct from sketch 73's image in RetryCase.
One issues direct services; the other uses the staged-argument protocol.
The service at 0x10100 is reached by positive JAL displacements below 256. -/
namespace Retry.Fixture
open IOProof

private def li (rd value : Nat) := value * 0x100000 + rd * 0x80 + 0x13
private def callAt (i : Nat) := (256 - i * 4) * 0x100000 + 0xef

-- Both paths print (42,9), query (42,10000), then branch back on zero
-- or return to PC zero. 10000 = (2 << 12) + 1808.
def direct : Binary :=
  { (default : Binary) with
    setup := 65536, attach := 65792,
    text := #[
      li 5 25, li 10 42, li 11 9, callAt 3,
      li 5 26, li 10 42, 0x000025b7, 0x71058593, callAt 8,
      0xfc050ee3, 0x00000067] }

def staged : Binary :=
  { (default : Binary) with
    translated := 65536, operation := 65792,
    text := #[
      li 10 6, li 11 0, li 12 42, callAt 3,
      li 10 6, li 11 1, li 12 9, callAt 7,
      li 10 7, li 11 25, li 12 2, callAt 11,
      li 10 6, li 11 0, li 12 42, callAt 15,
      li 10 6, li 11 1, 0x00002637, 0x71060613, callAt 20,
      li 10 7, li 11 26, li 12 2, callAt 24,
      0xf8050ee3, 0x00000067] }

def fixture : Model := ⟨direct,staged,#[],Array.replicate 27 [32,32]⟩

theorem offlinePairs (n : Nat) : recurring fixture (offline fixture (2+2*n)) = true :=
  repeat_cycle fixture 2 (by native_decide) n

theorem lateSuccess (n : Nat) :
    connectedTrace fixture (2+2*n) [] = some [⟨0,0,0,[0]⟩] := by
  rw [late_return fixture 2 (offlinePairs 0) n]
  native_decide

theorem allReplies (n : Nat) :
    Agree (Retry.observe fixture false) (Retry.observe fixture true) n (Retry.start fixture) :=
  agreement fixture 6 (by native_decide) n

-- Mutate the translated timeout from 10,000 to 10,001 without altering
-- control flow or service identity. The paired observation must reject it.
def drift : Model :=
  { fixture with port := { staged with text := staged.text.set! 19 0x71160613 } }

theorem rejectsDrift : (offline drift 2).isNone = true := by native_decide

-- Starting at setup exercises the queue and both query replies. After
-- connection this small fixture needs no further service calls.
theorem findPath : returnPath fixture 6 (Retry.start fixture) = some [0,1] := by native_decide
theorem insufficientBudget : returnPath fixture 1 (Retry.start fixture) = none := by native_decide
theorem rejectBadSuffix : verifiedSuffix drift 2 6 = false := by native_decide

theorem certifiedReturn :
    ∃ tail, ∃ trace : List Request, returnSuffix fixture 2 6 = some tail ∧
      trace.getLast?.map Request.code = some 0 ∧
      ∀ n : Nat, connectedTrace fixture (2+2*n) tail = some trace :=
  completeAfterDelay fixture 2 6 (offlinePairs 0) (by native_decide)

#print axioms certifiedReturn
#print axioms lateSuccess
#print axioms allReplies
#print axioms rejectsDrift
end Retry.Fixture
