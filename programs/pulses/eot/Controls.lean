import Wide

namespace EOT

-- The certificate checker is exercised without pretending to load RV32.
-- A short observer has both a failed-initialization path and a stable
-- return. Malformations include a wrong error message and a broken poll.
def fixture (msg : Nat) (fault : Bool) : Observe Nat
  | 0 => some ⟨(970,2,400000),[0,1], fun v => if v = 0 then 1 else 2⟩
  | 1 => some ⟨(960,msg,0),[0], fun _ => 2⟩
  | 2 => some ⟨(0,0,0),[1], fun _ => if fault then 3 else 2⟩
  | _ => none

def fragment : List Action := [⟨(970,2,400000),some (960,393075566,0)⟩]

theorem controls :
    certify (fixture 393075566 false) 4 fragment 0 = true ∧
    certify (fixture 393075567 false) 4 fragment 0 = false ∧
    certify (fixture 393075566 true) 4 fragment 0 = false ∧
    certify (fixture 393075566 false) 2 fragment 0 = false ∧
    submitted 2 ≠ submitted 1 := by decide
#print axioms controls
end EOT

namespace EOT
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Replay the real call plan and drop one high symbol. An observer that
-- checks only return state would accept both.
theorem schedule :
    certify portObserver 34 port port = true ∧
    certify portObserver 34 port (port.eraseIdx 15) = false ∧
    certify portObserver 33 port port = false := by decide
#print axioms schedule
end EOT
