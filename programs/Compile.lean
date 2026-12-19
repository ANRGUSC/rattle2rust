import Exec
namespace Embedded

-- Compile control to continuations. Each loop installs its own break
-- destination. A helper installs a return destination local to the call.
abbrev K := Flow → M Flow
def lower : Nat → Cmd → K → M Flow
 | 0, _, _ => throw "fuel"
 | _+1, .skip, k => k .next
 | _+1, .leave, k => k .leave
 | _+1, .stop, k => k .stop
 | _+1, .assign i x, k => assign i x >>= k
 | _+1, .store i x, k => store i x >>= k
 | _+1, .effect x, k => do discard (eval x); k .next
 | n+1, .seq p q, k => lower n p fun
   | .next => lower n q k
   | f => k f
 | n+1, .scope p, k => lower n p fun
   | .stop => throw "break escaped"
   | _ => k .next
 | n+1, .cond t p q, k => do
   if (← eval t) != 0 then lower n p k else lower n q k
 | n+1, .cycle t p, k => do
   if (← eval t) == 0 then k .next else
     lower n p fun
       | .next => lower n (.cycle t p) k
       | .leave => k .leave
       | .stop => k .next

theorem correct (n : Nat) (p : Cmd) (k : K) :
    lower n p k = (execute n p >>= k) := by
  induction n generalizing p k with
  | zero => rfl
  | succ n ih =>
    cases p <;> simp only [lower,execute,ih,bind_assoc,pure_bind]
    all_goals try rfl
    all_goals
      apply congrArg (Bind.bind _)
      funext x
      first | cases x <;> rfl | split <;> try rfl
    rw [bind_assoc]
    apply congrArg (Bind.bind _)
    funext f
    cases f <;> rfl

def compiled (n : Nat) (p : Cmd) : M Flow := lower n p pure

theorem same (n : Nat) : compiled n = execute n := by
  funext p
  simp [compiled,correct]

theorem sameReplay (n : Nat) (c : Case) :
    replay c (compiled n) = replay c (execute n) := by rw [same]

#print axioms sameReplay
end Embedded
