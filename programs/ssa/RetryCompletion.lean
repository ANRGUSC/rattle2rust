import RetryCase
import RetrySearch

/-! Only run with the hash-checked model produced by retry.py. All constants
specific to sketch 73 live in RetryCase. The checked relation's cardinality
limits search, while replay certifies the actual witness independently. -/
namespace Retry
open IOProof

theorem radioReturns :
    ∃ tail, ∃ trace : List Request, returnSuffix radio retryEntry pairedStates = some tail ∧
      trace.getLast?.map Request.code = some 0 ∧
      ∀ n : Nat, connectedTrace radio (retryEntry+2*n) tail = some trace :=
  completeAfterDelay radio retryEntry pairedStates (forever_offline 0) (by native_decide)

#eval returnSuffix radio retryEntry pairedStates
#print axioms radioReturns
end Retry
