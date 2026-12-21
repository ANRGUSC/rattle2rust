import LoopCore
import UART

namespace Weighted.Loop
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Writes := List (Word × Word)

/-- The linked firmware has a do-while loop. A zero fuel run fails, as
    does a branch to anything except the loop head or the END trailer. -/
def executeLoop (m : Memory) : Nat → Registers → Option (Word × Writes)
  | 0, _ => none
  | n+1, r => do
    let (pc, s) ← walk m 12 (pcAt 0x5c) r
    guard (pc == pcAt 0x7c)
    let f ← uartRun s
    let (dest, t) ← step m (pcAt 0x58) f
    if dest == pcAt 0x146 then return (t 8, uartOutput s)
    guard (dest == pcAt 0x5c)
    let (last, more) ← executeLoop m n t
    return (last, uartOutput s ++ more)

/-- Stable word reads starting at the ticks field. Require the first end
    pointer match exactly after all readings, not an earlier alias. -/
def layout (m : Memory) (ptr limit : Word) : List Reading → Prop
  | [] => ptr = limit
  | x :: xs => ptr ≠ limit ∧ sample m ptr = x ∧ layout m (ptr + 12) limit xs

def expected (total : Nat) : List Reading → Writes
  | [] => []
  | s :: ss =>
    let next := total + contribution s
    (uartLine (BitVec.ofNat 32 next)).map (fun w => (0x60000000, w)) ++ expected next ss

private theorem keep_constants (r s : Registers) (same : stable r s)
    (ok : uartConstants r) : uartConstants s := by
  rcases same with ⟨_, _, a, b, c, d, e, f, g, h⟩
  unfold uartConstants
  rw [a, b, c, d, e, f, g, h]
  exact ok

/-- Executing from the linked loop head reaches the trailer in exactly
    one iteration per reading. The resulting MMIO trace contains every
    intermediate modular total. -/
theorem compiled (m : Memory) (ss : List Reading) (r : Registers) (total : Nat)
    (nonempty : ss ≠ []) (ok : uartConstants r) (initial : r 8 = BitVec.ofNat 32 total)
    (data : layout m (r 9) (r 26) ss) :
    executeLoop m ss.length r =
      some (BitVec.ofNat 32 (total + (ss.map contribution).sum), expected total ss) := by
  induction ss generalizing r total with
  | nil => contradiction
  | cons x xs ih =>
    rw [layout] at data
    obtain ⟨_, reading, rest⟩ := data
    obtain ⟨s, enter, same, equal, value⟩ := head m r
    rw [initial, reading, one_reading] at value
    have saved : s 8 = BitVec.ofNat 32 (total + contribution x) := (Option.some.inj value).symm
    have constants := keep_constants r s same ok
    obtain ⟨f, out, f8, f9, _, f26⟩ := uart_execution s constants.2.2.2.2.2.2.2
    have line := uart_line s constants equal
    rw [saved] at line
    have next : layout m (f 9) (f 26) xs := by
      rw [f9, same.1, f26, same.2.1]
      exact rest
    rw [List.length_cons, executeLoop, enter]
    cases xs with
    | nil =>
      rw [layout] at next
      simp [guard, out, control, next, f8, saved, line, expected]
    | cons y ys =>
      have more := ih f (total + contribution x) (by simp) (uart_preserves s f constants out)
        (f8.trans saved) next
      rw [layout] at next
      have unequal := next.1
      rw [List.length_cons] at more
      simp [show pcAt 0x5c ≠ pcAt 0x146 by decide, guard, out, control, unequal, more, line, expected, regroup]

theorem implements_stream (m : Memory) (ss : List Reading) (r : Registers) (total : Nat)
    (scratch : Nat → Registers) (nonempty : ss ≠ []) (ok : uartConstants r)
    (initial : r 8 = BitVec.ofNat 32 total) (data : layout m (r 9) (r 26) ss) :
    (executeLoop m ss.length r).map Prod.fst = stream scratch ss (BitVec.ofNat 32 total) := by
  rw [compiled m ss r total nonempty ok initial data, all_streams]
  rfl

def firmware (m : Memory) (r : Registers) : Option (Word × Writes) := do
  let (pc, first) ← walk m 14 (pcAt 0x1a) r
  guard (pc == pcAt 0x5c)
  executeLoop m 12 first

theorem fixed_buffer (m : Memory) (ss : List Reading) (r : Registers)
    (size : ss.length = 12) (data : layout m ticksStart ticksLimit ss) :
    firmware m r = some (BitVec.ofNat 32 (0xfffffffa + (ss.map contribution).sum),
                         expected 0xfffffffa ss) := by
  obtain ⟨s, enter, ptr, limit, initial, uart, a, b, c, d, e, f, g⟩ := setup m r
  have ok : uartConstants s := ⟨a, b, c, d, e, f, g, uart⟩
  have layout' : layout m (s 9) (s 26) ss := by rw [ptr, limit]; exact data
  have nonempty : ss ≠ [] := by intro h; simp [h] at size
  have result := compiled m ss s 0xfffffffa nonempty ok initial layout'
  rw [size] at result
  simp [guard, firmware, enter, result]

#print axioms compiled
#print axioms implements_stream
#print axioms fixed_buffer
end Weighted.Loop
