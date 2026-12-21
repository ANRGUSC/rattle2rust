import Loaded
import Predicates

namespace Weighted.Loop
open Sensor
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- Value component of each printed return goal, specialized to 32 bits.
    Primitive binders are substituted in the order printed by Rattle. -/
theorem weighted_return (a b c : Nat) :
    weightedSpec a b c = weightedProducer a b c := rfl

theorem advance_return (a b : Nat) :
    advanceSpec a b = advanceProducer a b := rfl

#print axioms weighted_return
#print axioms advance_return

/-- The only domain restriction is the declared u32 type. The two postconditions
    determine the results uniquely in both directions, including at overflow. -/
theorem weighted_iff (a b c out : Word) :
    out.toNat = weightedSpec a.toNat b.toNat c.toNat ↔ out = weighted a b c := by
  have h : (weighted a b c).toNat = weightedSpec a.toNat b.toNat c.toNat := by
    rw [weighted_return]
    simp only [weighted, weightedProducer, BitVec.toNat_mul, BitVec.toNat_add]
  rw [← h]
  exact ⟨fun e => by simpa using congrArg (BitVec.ofNat 32) e, fun e => congrArg BitVec.toNat e⟩

theorem advance_iff (a b out : Word) :
    out.toNat = advanceSpec a.toNat b.toNat ↔ out = advance a b := by
  have h : (advance a b).toNat = advanceSpec a.toNat b.toNat := by
    rw [advance_return]
    simp only [advance, advanceProducer, BitVec.toNat_add]
  rw [← h]
  exact ⟨fun e => by simpa using congrArg (BitVec.ofNat 32) e, fun e => congrArg BitVec.toNat e⟩

def update (total : Word) (s : Reading) : Word :=
  BitVec.ofNat 32 (advanceSpec total.toNat
    (weightedSpec s.left.toNat s.right.toNat s.ticks.toNat))

theorem update_eq (total : Nat) (s : Reading) :
    update (BitVec.ofNat 32 total) s = BitVec.ofNat 32 (total + contribution s) := by
  let t := BitVec.ofNat 32 total
  let amount := weighted s.left s.right s.ticks
  have w := (weighted_iff s.left s.right s.ticks amount).mpr rfl
  have a := (advance_iff t amount (advance t amount)).mpr rfl
  change BitVec.ofNat 32 (advanceSpec t.toNat _) = _
  rw [← w, ← a, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h := one_reading total s (fun _ => 0)
  rw [matches_parsed] at h
  exact Option.some.inj h

def specification (t : Word) : List Reading → Word × Writes
  | [] => (t, [])
  | s :: ss =>
    let v := update t s
    let later := specification v ss
    (later.1, (uartLine v).map (fun w => (0x60000000, w)) ++ later.2)

theorem specification_eq (total : Nat) (ss : List Reading) :
    specification (BitVec.ofNat 32 total) ss =
    (BitVec.ofNat 32 (total + (ss.map contribution).sum), expected total ss) := by
  induction ss generalizing total with
  | nil => rfl
  | cons s ss ih =>
    simp only [specification, update_eq, ih, expected, List.map_cons, List.sum_cons, regroup]

theorem empty_input (t : Word) : specification t [] = (t, []) := rfl

/-- Composition preserves every intermediate UART store, even if the join wraps. -/
theorem split_input (t : Word) (xs ys : List Reading) :
    specification t (xs ++ ys) =
      let prefixRun := specification t xs
      let suffixRun := specification prefixRun.1 ys
      (suffixRun.1, prefixRun.2 ++ suffixRun.2) := by
  induction xs generalizing t with
  | nil => simp [specification]
  | cons x xs ih =>
    simp only [List.cons_append, specification, ih, List.append_assoc]

theorem exact_input (t : Word) (ss : List Reading) :
    (specification t ss).1.toNat = t.toNat + (ss.map contribution).sum ↔
    t.toNat + (ss.map contribution).sum < 2^32 := by
  have h := specification_eq t.toNat ss
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  rw [h, BitVec.toNat_ofNat]
  exact ⟨fun eq => eq ▸ Nat.mod_lt _ (by decide : 0 < 2^32), Nat.mod_eq_of_lt⟩

#print axioms empty_input
#print axioms split_input
#print axioms exact_input

theorem source_loop (m : Memory) (ss : List Reading) (r : Registers)
    (ne : ss ≠ []) (ok : uartConstants r) (data : layout m (r 9) (r 26) ss) :
    executeLoop m ss.length r = some (specification (r 8) ss) := by
  have initial : r 8 = BitVec.ofNat 32 (r 8).toNat := by simp
  rw [compiled m ss r _ ne ok initial data]
  exact congrArg some (by simpa using (specification_eq (r 8).toNat ss).symm)

/-- This is an entry-to-WFI result with the linked array and an MMIO store
    trace. It says nothing about UART delivery or external interrupts. -/
theorem source_boot (r : Registers) :
    runLoaded linkedSegment r =
      some ((specification (BitVec.ofNat 32 0xfffffffa) fixture).1,
            (specification (BitVec.ofNat 32 0xfffffffa) fixture).2 ++ endWrites,
            pcAt 0x160) := by
  rw [certified_boot, specification_eq, exact_uart, List.map_append]
  rfl

#print axioms weighted_iff
#print axioms advance_iff
#print axioms update_eq
#print axioms specification_eq
#print axioms source_loop
#print axioms source_boot
end Weighted.Loop

open Lean Weighted Weighted.Loop in
run_cmd do
  let env ← getEnv
  for (name, required) in [
      (``weighted_iff, ``weighted_return), (``advance_iff, ``advance_return),
      (``source_boot, ``certified_boot), (``source_boot, ``specification_eq),
      (``source_loop, ``compiled), (``source_loop, ``specification_eq),
      (``specification_eq, ``update_eq), (``update_eq, ``weighted_iff),
      (``update_eq, ``advance_iff), (``update_eq, ``one_reading)] do
    let some d := env.find? name | throwError "missing {name}"
    let some body := d.value? true | throwError "missing proof {name}"
    unless body.getUsedConstants.contains required do
      throwError "missing dependency {name} -> {required}"
  logInfo "Verified sensor contract dependencies"
