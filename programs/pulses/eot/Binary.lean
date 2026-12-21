import Wide
import RV

namespace EOT

def observer (b : IOProof.Binary) (rust : Bool) : Observe IOProof.CPU := fun s => do
  let a ← IOProof.observe b rust s
  let q := a.request
  return ⟨(q.code,q.x,q.y),q.replies,a.resume⟩

def image := (IOProof.read (include_str "binary.json")).getD default

-- Run only after checking the exact extracted RV32 pair digest.
theorem concrete :
    certify (observer image false) 64 source (IOProof.start image).1 = true ∧
    certify (observer image true) 64 source (IOProof.start image).2 = true := by
  native_decide

theorem linked (n : Nat) :
    Follows (observer image false) n source (IOProof.start image).1 ∧
    Follows (observer image true) n source (IOProof.start image).2 :=
  ⟨sound _ 64 source _ concrete.1 n, sound _ 64 source _ concrete.2 n⟩

#print axioms linked
end EOT
