import Retry
namespace Retry
open IOProof

/-! Search for one complete setup return after a successful connection.
This is witness discovery only. The theorem checks the candidate with
`connectedTrace` and does not need completeness or soundness of the search. -/

private abbrev Work := List (Pair State × List Nat) × List (Pair State)

private def enqueue (rev : List Nat) (work : Work) (edge : Nat × Pair State) : Work :=
  if work.2.contains edge.2 then work
  else (work.1 ++ [(edge.2,edge.1::rev)],edge.2::work.2)

-- A queue entry carries the reversed list of replies that reached the pair.
-- Mark at enqueue, including when two different replies have the same target.
private def breadth (m : Model) : Nat → Work → Option (List Nat)
  | 0, _ => none
  | _+1, ([],_) => none
  | fuel+1, ((p,rev)::todo,seen) => do
    let (req,next) ← successors (observe m false) (observe m true) p
    if req.code == 0 then return rev.reverse
    let edges := req.replies.zip next
    breadth m fuel (edges.foldl (enqueue rev) (todo,seen))

def returnPath (m : Model) (budget : Nat) (p : Pair State) :=
  breadth m budget ([(p,[])],[p])

def returnSuffix (m : Model) (base budget : Nat) : Option (List Nat) :=
  connect m (offline m base) >>= returnPath m budget

-- Reject missing, incomplete and nonterminal witnesses. Replay runs both
-- instruction interpreters, checking every argument and allowed response.
def verifiedSuffix (m : Model) (base budget : Nat) : Bool :=
  match returnSuffix m base budget with
  | none => false
  | some tail =>
    match connectedTrace m base tail with
    | none => false
    | some trace => decide (trace.getLast?.map Request.code = some 0)

theorem completeAfterDelay (m : Model) (base budget : Nat)
    (cycle : recurring m (offline m base) = true)
    (cert : verifiedSuffix m base budget = true) :
    ∃ tail, ∃ trace : List Request, returnSuffix m base budget = some tail ∧
      trace.getLast?.map Request.code = some 0 ∧
      ∀ n : Nat, connectedTrace m (base+2*n) tail = some trace := by
  unfold verifiedSuffix at cert
  split at cert
  · contradiction
  · rename_i tail found
    split at cert
    · contradiction
    · rename_i trace checked
      exact ⟨tail,trace,found,of_decide_eq_true cert,
        fun n => (late_return m base cycle n tail).trans checked⟩

#print axioms completeAfterDelay
end Retry
