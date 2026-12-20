import RV
open IOProof
namespace PulseCheck

-- This demands *all* replies on the way to setup return, including both
-- failures and successes. The checked sequence is projected at the driver
-- interface. No timing claim about pins follows from a submitted buffer.
abbrev Packet := Nat × Nat × Nat

def sends (b : Binary) (rust : Bool) : Nat → CPU → List Packet → Bool
  | 0,_,_ => false
  | fuel+1,s,xs =>
    match observe b rust s with
    | none => false
    | some a =>
      let q := a.request
      if q.code == 0 then xs.isEmpty
      else
        let next := fun ys => !q.replies.isEmpty &&
          q.replies.all (fun r => sends b rust fuel (a.resume r) ys)
        if q.code ≥ 970 then
          match xs with
          | [] => false
          | p :: ps => p == (q.code,q.x,q.y) && next ps
        else next xs

def buffer (hi lo : Nat) : List Packet :=
  [(970,2,400000),(971,2,1),(972,2,1),(973,32769,0),(974,2,4294967295),
   (972,2,hi+lo)] ++ List.replicate hi (973,57768,57768) ++
    List.replicate lo (973,25000,25000) ++ [(974,2,4294967295)]

def test (b : Binary) (hi lo : Nat) : Bool :=
  sends b false 64 (start b).1 (buffer hi lo) &&
  sends b true 64 (start b).2 (buffer hi lo)

def image := (IOProof.read (include_str "../../build/pulses/RMT_EndOfTransmissionState/binary.json")).getD default

theorem requested : test image 8 7 = true := by native_decide
theorem notSymmetric : test image 8 8 = false := by native_decide

def ms (symbols : Nat) := symbols * 2 * 25000 * 1000 / 400000
theorem nominal : ms 8 = 1000 ∧ ms 7 = 875 := by decide
#print axioms requested
end PulseCheck
