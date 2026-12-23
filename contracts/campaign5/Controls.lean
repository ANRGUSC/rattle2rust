import Composition

namespace Campaign5
def retBytes : List Nat := [0x67,0x80,0,0]
def subBytes : List Nat := [0x33,0x05,0xb5,0x40] ++ retBytes

example : validate [.wrapSub] subBytes = true := by rfl
example : validate [.wrapAdd] subBytes = false := by rfl
example : validate [.wrapSub] [0x33,0x05,0xb5,0x40] = false := by rfl
example : validate [.wrapSub] (subBytes ++ [0]) = false := by rfl
example : validate [.wrapSub] (retBytes ++ subBytes) = false := by rfl
example : validate [.wrapSub] ([0x13,0,0,0] ++ retBytes) = false := by rfl
example : validate [.wrapSub] ([0x133,0x05,0xb5,0x40] ++ retBytes) = false := by rfl
example : validate [.wrapAdd] ([0x33,0x85,0xa5,0x00] ++ retBytes) = true := by rfl

-- The check is non-vacuous. A known admitted image satisfies a contract on
-- an inhabited domain (there are 2^32 pairs x = y), and the output is zero.
def equalInputs : Contract :=
  ⟨fun x y => x = y, fun _ _ r => r = 0⟩

theorem subtraction_equal (x y : W) (h : equalInputs.pre x y) :
    run subBytes x y = some 0 := by
  rw [validated_correct [.wrapSub] subBytes rfl x y]
  change x = y at h
  subst y
  change some (x - x) = some 0
  simp

theorem sub_spec : Satisfies [.wrapSub] equalInputs := by
  intro x y h
  change x = y at h
  subst y
  change x - x = 0
  simp

example : equalInputs.pre (5 : W) 5 := by rfl
example : run subBytes (5 : W) 5 = some 0 := by rfl
example : run subBytes (5 : W) 4 = some 1 := by rfl
example : ¬ equalInputs.post 5 5 1 := by change (1 : W) ≠ 0; decide
#print axioms subtraction_equal
#print axioms sub_spec
end Campaign5
