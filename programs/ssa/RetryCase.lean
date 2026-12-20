import Retry

open IOProof
namespace Retry

def radio := loadModel (include_str "../../build/ssa/073/retry.json")

theorem paired : verify radio 80 = true := by native_decide

theorem all_replies (n : Nat) :
    Agree (observe radio false) (observe radio true) n (start radio) :=
  agreement radio 80 paired n

theorem forever_offline (n : Nat) :
    recurring radio (offline radio (12+2*n)) = true :=
  repeat_cycle radio 12 (by native_decide) n

-- Redirect an actual two-argument connected request to a two-argument
-- println. Neither a change of arity nor a decoding fault is needed.
def redirected : Model :=
  let i := (0x10c18-0x10000)/4
  { radio with port := { radio.port with text := radio.port.text.set! i 0x01900593 } }

theorem detected :
    radio.port.text[(0x10c18-0x10000)/4]? = some 0x01a00593 ∧
    (explore (observe redirected false) (observe redirected true)
             50000 [start redirected] {}).isNone = true := by native_decide

#print axioms all_replies
#print axioms forever_offline
#print axioms detected
end Retry
