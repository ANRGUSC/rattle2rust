import Std
import Image

namespace Weighted

abbrev Word := BitVec 32
abbrev Registers := Nat → Word

inductive Op where
  | add (d s : Nat)
  | mv (d s : Nat)
  | mul (d a b : Nat)
  | ret
deriving DecidableEq, Repr

-- Decode only the required subset. A return must be the final instruction.
def decode : List Nat → Option (List Op)
  | a :: b :: rest => do
    let h := a + 256 * b
    if h == 0x8082 && rest.isEmpty then return [.ret]
    if h &&& 0xe003 == 0x8002 then
      let d := (h >>> 7) &&& 31
      let s := (h >>> 2) &&& 31
      guard (d != 0 && s != 0)
      let op : Op := if h &&& 0x1000 == 0 then .mv d s else .add d s
      return op :: (← decode rest)
    let c :: e :: rest' := rest | none
    let inst := h + 65536 * (c + 256 * e)
    guard (inst &&& 0xfe00707f == 0x02000033)
    return .mul ((inst >>> 7) &&& 31) ((inst >>> 15) &&& 31)
      ((inst >>> 20) &&& 31) :: (← decode rest')
  | _ => none

def put (r : Registers) (d : Nat) (v : Word) : Registers :=
  fun i => if d != 0 && i == d then v else r i

def run : List Op → Registers → Option (Word × Registers)
  | .mv d s :: xs, r => run xs (put r d (r s))
  | .add d s :: xs, r => run xs (put r d (r d + r s))
  | .mul d a b :: xs, r => run xs (put r d (r a * r b))
  | [.ret], r => some (r 1 &&& 0xfffffffe, r)
  | _, _ => none

def call (bytes : List Nat) (r : Registers) :=
  (decode bytes).bind (fun ops => run ops r)

theorem decoded :
    decode weightCode = some [.add 10 11, .mul 10 10 12, .ret] ∧
    decode advanceCode = some [.add 10 11, .ret] := by
  decide

-- All registers except a0 are preserved. Neither routine accesses data memory.
theorem execute (r : Registers) :
    call weightCode r = some (r 1 &&& 0xfffffffe,
      put (put r 10 (r 10 + r 11)) 10 ((r 10 + r 11) * r 12)) ∧
    call advanceCode r = some (r 1 &&& 0xfffffffe, put r 10 (r 10 + r 11)) := by
  unfold call
  rw [decoded.1, decoded.2]
  exact ⟨rfl, rfl⟩

-- The mutant loses the left channel. With left=1, right=2 and ticks=4
-- this changes the contribution from 12 to 8.
def witness : Registers := fun i => match i with
  | 10 => 1
  | 11 => 2
  | 12 => 4
  | _ => 0

theorem lost_channel :
    (call weightCode witness).map (fun x => x.2 10) = some 12 ∧
    (call changed witness).map (fun x => x.2 10) = some 8 := by
  decide

#print axioms lost_channel
#print axioms decoded
#print axioms execute
end Weighted
