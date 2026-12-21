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

-- The continuation exists, even if the first successful query follows
-- arbitrarily many failed pairs. No new native evaluation is required.
theorem connected_after_delay :
    ∃ t, ∀ n : Nat, connect radio (offline radio (12+2*n)) = some t :=
  delayedConnection radio 12 (forever_offline 0)

-- The equality includes rejected suffixes. A successful check at the first
-- retry therefore witnesses the same complete setup trace for every delay.
theorem after_retries (n : Nat) :
    connect radio (offline radio (12+2*n)) = connect radio (offline radio 12) :=
  late_connect radio 12 (forever_offline 0) n

theorem later_connection (n : Nat) (tail : List Nat) :
    connectedTrace radio (12+2*n) tail = connectedTrace radio 12 tail :=
  late_return radio 12 (forever_offline 0) n tail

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
#print axioms connected_after_delay
#print axioms after_retries
#print axioms later_connection
#print axioms detected
end Retry
