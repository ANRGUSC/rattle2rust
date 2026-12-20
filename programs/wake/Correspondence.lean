import Boot
import External
import Touch
import TraceIR

open Embedded
namespace Wake

inductive Kind where
  | timer | external | touch

structure Reading where
  cause : Fin 4294967296
  pad : Fin 4294967296

def original (k : Kind) (n : Nat) (x : Reading) : Option (Nat × Array Row) :=
  (match k with
   | .timer => llvmTimerWakeUp
   | .external => llvmExternalWakeUp
   | .touch => llvmTouchWakeUp) n x.cause.val x.pad.val

def port : Kind → Cmd
  | .timer => TimerWakeUp
  | .external => ExternalWakeUp
  | .touch => TouchWakeUp

-- The C++ side chooses the call sequence. The Rattle side must check each
-- operation and both arguments, consume exactly ten rows and retain the count.
theorem single (k : Kind) (n : Nat) (x : Reading) (hn : n < 2147483647) :
    ∃ trace, original k n x = some (n+1, trace) ∧
      boot (port k) n trace = .ok (n+1) := by
  cases k
  · exact ⟨_, timerTrace n _ _ hn x.cause.isLt, timerStep n _ hn x.cause.isLt⟩
  · exact ⟨_, externalTrace n _ _ hn x.cause.isLt, externalStep n _ hn x.cause.isLt⟩
  · exact ⟨_, touchTrace n _ _ hn x.cause.isLt, touchStep n _ _ x.pad.isLt hn x.cause.isLt⟩

def upstream (k : Kind) (n : Nat) : List Reading → Option (Nat × List (Array Row))
  | [] => some (n,[])
  | x::xs => do
    let (m,t) ← original k n x
    let (last,ts) ← upstream k m xs
    return (last,t::ts)

def replayBoots (k : Kind) (n : Nat) : List (Array Row) → Except String Nat
  | [] => .ok n
  | t::ts => do replayBoots k (← boot (port k) n t) ts

theorem allBoots (k : Kind) (n : Nat) (xs : List Reading)
    (ok : n + xs.length ≤ 2147483647) :
    ∃ ts, upstream k n xs = some (n + xs.length, ts) ∧ ts.length = xs.length ∧
          replayBoots k n ts = .ok (n + xs.length) := by
  induction xs generalizing n with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at ok
    obtain ⟨t,cpp,rt⟩ := single k n x (by omega)
    obtain ⟨ts,rest,size,run⟩ := ih (n+1) (by omega)
    refine ⟨t::ts, ?_, by simp [size], ?_⟩
    · simp [upstream,cpp,rest,show n+1+xs.length = n+(xs.length+1) by omega]
    · rw [replayBoots,rt]
      change replayBoots k (n+1) ts = _
      rw [run,List.length_cons,show n+1+xs.length = n+(xs.length+1) by omega]

#print axioms single
#print axioms allBoots
end Wake
