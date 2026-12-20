import Std
open BitVec
namespace RattleCaller

abbrev W := BitVec 32

inductive Op where
  | bez (r : Nat) (rel : Int) | bnz (r : Nat) (rel : Int)
  | srli (rd rs shamt : Nat) | mv (rd rs : Nat)
  | auipc (rd : Nat) (imm : Int) | tail (rs : Nat) (imm : Int)
  | li (rd : Nat) (imm : Int) | sltu (rd lhs rhs : Nat)
  | sub (rd rs : Nat) | ret
deriving DecidableEq, Repr

def bits (inst off width : Nat) : Nat := (inst >>> off) &&& ((1 <<< width) - 1)

def signed (n width : Nat) : Int := if n < (1 <<< (width - 1) : Nat)
  then n else (n : Int) - (1 <<< width : Nat)

def cBranch (w : Nat) : Int :=
  signed (bits w 12 1 * 256 + bits w 5 2 * 64 + bits w 2 1 * 32 +
    bits w 10 2 * 8 + bits w 3 2 * 2) 9

def decode (w : Nat) : Option (Nat × Op) := do
  let rd := bits w 7 5
  let rs := bits w 15 5
  let rm := bits w 20 5
  if w < 65536 && bits w 0 2 == 1 && bits w 13 3 == 6 then
    return (2, .bez (8 + bits w 7 3) (cBranch w))
  else if w < 65536 && bits w 0 2 == 1 && bits w 13 3 == 7 then
    return (2, .bnz (8 + bits w 7 3) (cBranch w))
  else if w < 65536 && bits w 0 2 == 1 && bits w 13 3 == 2 && rd != 0 then
    return (2, .li rd (signed (bits w 12 1 * 32 + bits w 2 5) 6))
  else if w < 65536 && bits w 0 2 == 2 && bits w 12 4 == 8 &&
    rd != 0 && bits w 2 5 != 0 then
    return (2, .mv rd (bits w 2 5))
  else if w < 65536 && bits w 0 2 == 1 && bits w 10 6 == 35 &&
    bits w 5 2 == 0 then
    return (2, .sub (8 + bits w 7 3) (8 + bits w 2 3))
  else if w == 0x8082 then
    return (2, .ret)
  else if bits w 0 7 == 0x13 && bits w 12 3 == 5 && bits w 25 7 == 0 then
    return (4, .srli rd rs rm)
  else if bits w 0 7 == 0x17 then
    return (4, .auipc rd (signed ((w >>> 12) <<< 12) 32))
  else if bits w 0 7 == 0x67 && rd == 0 && bits w 12 3 == 0 then
    return (4, .tail rs (signed (bits w 20 12) 12))
  else if bits w 0 7 == 0x33 && bits w 12 3 == 3 && bits w 25 7 == 0 then
    return (4, .sltu rd rs rm)
  else none

def fetch (bytes : List Nat) (pc : Nat) : Option (Nat × Op) := do
  let x ← bytes[pc]?
  let y ← bytes[pc + 1]?
  let h := x + 256*y
  if h % 4 != 3 then decode h else
    let z ← bytes[pc + 2]?
    let w ← bytes[pc + 3]?
    decode (h + 65536*z + 16777216*w)

abbrev R := Nat → W

def upd (r : R) (d : Nat) (v : W) : R :=
  fun i => if d != 0 && i == d then v else r i

-- pc is relative to the first symbol (the virtual displacement math is
-- invariant under moving the entire captured window in this ELF).
def evaluate (code : List Nat) : Nat → Nat → R → Option W
  | 0, _, _ => none
  | fuel+1, pc, r => do
    let (size, op) ← fetch code pc
    let next := pc + size
    match op with
    | .bez rs off =>
      evaluate code fuel (if r rs == 0 then ((pc : Int) + off).toNat else next) r
    | .bnz rs off =>
      evaluate code fuel (if r rs != 0 then ((pc : Int) + off).toNat else next) r
    | .srli d s n => evaluate code fuel next (upd r d (r s >>> n))
    | .mv d s => evaluate code fuel next (upd r d (r s))
    | .auipc d off => evaluate code fuel next (upd r d (BitVec.ofInt 32 ((pc : Int) + off)))
    | .tail s off => evaluate code fuel (((r s).toInt + off).toNat &&& 0xfffffffe) r
    | .li d imm => evaluate code fuel next (upd r d (BitVec.ofInt 32 imm))
    | .sltu d s t =>
      evaluate code fuel next (upd r d (if r s < r t then 1 else 0))
    | .sub d s => evaluate code fuel next (upd r d (r d - r s))
    | .ret => some (r 10)

def code : List Nat := [
  0x11,0xc9,0x13,0xd5,0x55,0x01,0x19,0xe5,0x2e,0x85,0xb2,0x85,
  0x17,0x03,0x00,0x00,0x67,0x00,0xc3,0x00,0x7d,0x55,0x82,0x80,
  0x81,0xc5,0xb3,0x35,0xa0,0x00,0x0d,0x8d,0x82,0x80
]

-- The compressed branches, tail-call destination and saturating subtraction
-- are decoded from the actual linked bytes. This is not a Rust-source proof.
theorem decode_exact :
    ([0,2,6,8,10,12,16,20,22,24,26,30,32].map (fetch code)) =
      [some (2, .bez 10 20), some (4, .srli 10 11 21), some (2, .bnz 10 14),
       some (2, .mv 10 11), some (2, .mv 11 12), some (4, .auipc 6 0),
       some (4, .tail 6 12), some (2, .li 10 (-1)), some (2, .ret),
       some (2, .bez 11 8), some (4, .sltu 11 0 10), some (2, .sub 10 11),
       some (2, .ret)] := by decide

@[simp] theorem at0 : fetch code 0 = some (2, .bez 10 20) := by decide
@[simp] theorem at2 : fetch code 2 = some (4, .srli 10 11 21) := by decide
@[simp] theorem at6 : fetch code 6 = some (2, .bnz 10 14) := by decide
@[simp] theorem at8 : fetch code 8 = some (2, .mv 10 11) := by decide
@[simp] theorem at10 : fetch code 10 = some (2, .mv 11 12) := by decide
@[simp] theorem at12 : fetch code 12 = some (4, .auipc 6 0) := by decide
@[simp] theorem at16 : fetch code 16 = some (4, .tail 6 12) := by decide
@[simp] theorem at20 : fetch code 20 = some (2, .li 10 (-1)) := by decide
@[simp] theorem at22 : fetch code 22 = some (2, .ret) := by decide
@[simp] theorem at24 : fetch code 24 = some (2, .bez 11 8) := by decide
@[simp] theorem at26 : fetch code 26 = some (4, .sltu 11 0 10) := by decide
@[simp] theorem at30 : fetch code 30 = some (2, .sub 10 11) := by decide
@[simp] theorem at32 : fetch code 32 = some (2, .ret) := by decide

theorem s0 (n : Nat) (r : R) : evaluate code (n+1) 0 r = evaluate code n (if r 10 == 0 then 20 else 2) r := by rfl
theorem s2 (n : Nat) (r : R) : evaluate code (n+1) 2 r = evaluate code n 6 (upd r 10 (r 11 >>> 21)) := by rfl
theorem s6 (n : Nat) (r : R) : evaluate code (n+1) 6 r = evaluate code n (if r 10 != 0 then 20 else 8) r := by rfl
theorem s8 (n : Nat) (r : R) : evaluate code (n+1) 8 r = evaluate code n 10 (upd r 10 (r 11)) := by rfl
theorem s10 (n : Nat) (r : R) : evaluate code (n+1) 10 r = evaluate code n 12 (upd r 11 (r 12)) := by rfl
theorem s12 (n : Nat) (r : R) : evaluate code (n+1) 12 r = evaluate code n 16 (upd r 6 (BitVec.ofInt 32 12)) := by rfl
theorem s16 (n : Nat) (r : R) : evaluate code (n+1) 16 r = evaluate code n (((r 6).toInt + 12).toNat &&& 0xfffffffe) r := by rfl
theorem s20 (n : Nat) (r : R) : evaluate code (n+1) 20 r = evaluate code n 22 (upd r 10 (BitVec.ofInt 32 (-1))) := by rfl
theorem s22 (n : Nat) (r : R) : evaluate code (n+1) 22 r = some (r 10) := by rfl
theorem s24 (n : Nat) (r : R) : evaluate code (n+1) 24 r = evaluate code n (if r 11 == 0 then 32 else 26) r := by rfl
theorem s26 (n : Nat) (r : R) : evaluate code (n+1) 26 r = evaluate code n 30 (upd r 11 (if r 0 < r 10 then 1 else 0)) := by rfl
theorem s30 (n : Nat) (r : R) : evaluate code (n+1) 30 r = evaluate code n 32 (upd r 10 (r 10 - r 11)) := by rfl
theorem s32 (n : Nat) (r : R) : evaluate code (n+1) 32 r = some (r 10) := by rfl

def flag (x : Bool) : W := if x then 1 else 0
def init (same high : Bool) (row : W) (others : R) : R :=
  fun i => if i == 10 then flag same else if i == 11 then row else
           if i == 12 then flag high else if i == 0 then 0 else others i

def selected (high : Bool) (row : W) := if high = true ∧ row ≠ 0 then row - 1 else row

set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
theorem execute (same high : Bool) (row : W) (others : R) :
    evaluate code 16 0 (init same high row others) =
      some (if same = true ∧ row < (2097152 : W) then selected high row else 0xffffffff) := by
  have shift_guard : (row >>> 21) = 0#32 ↔ row < 2097152#32 := by
    rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.lt_def]
    change row.toNat / 2097152 = 0 ↔ row.toNat < 2097152
    omega
  have zero_lt_guard : 0#32 < row ↔ row ≠ 0#32 := by
    rw [BitVec.lt_def, ne_eq, BitVec.toNat_eq]
    change 0 < row.toNat ↔ ¬ row.toNat = 0
    omega
  cases same <;> cases high <;> by_cases h : row < 2097152#32 <;>
    by_cases z : row = 0#32 <;>
    simp [s0,s2,s6,s8,s10,s12,s16,s20,s22,s24,s26,s30,s32, init, flag, upd, selected, shift_guard, zero_lt_guard, h, z]

def initHelper (high : Bool) (row : W) (others : R) : R :=
  fun i => if i == 10 then row else if i == 11 then flag high else
           if i == 0 then 0 else others i

-- Standalone modular certificate for the exact ten callee bytes. Its
-- starting PC is 24 in the checked window, where the helper begins.
theorem execute_lower (high : Bool) (row : W) (others : R) :
    evaluate code 6 24 (initHelper high row others) = some (selected high row) := by
  have zero_lt_guard : 0#32 < row ↔ row ≠ 0#32 := by
    rw [BitVec.lt_def, ne_eq, BitVec.toNat_eq]
    change 0 < row.toNat ↔ ¬ row.toNat = 0
    omega
  cases high <;> by_cases h : row = 0#32 <;>
    simp [s24, s26, s30, s32, initHelper, flag, upd, selected, zero_lt_guard, h]

theorem lower_bound (high : Bool) (row : W) : selected high row ≤ row := by
  cases high
  · simp [selected]
  · by_cases z : row = 0#32
    · simp [selected, z]
    · have natNonzero : row.toNat ≠ 0 := by
        intro n
        apply z
        rw [BitVec.toNat_eq]
        exact n
      have one : (1 : W) ≤ row := by
        rw [BitVec.le_def]
        change 1 ≤ row.toNat
        omega
      have choose : selected true row = row - 1 := by
        unfold selected
        split
        · rfl
        · rename_i hn
          exact (hn ⟨rfl, z⟩).elim
      rw [choose, BitVec.le_def, BitVec.toNat_sub_of_le one]
      omega

theorem guarded_index (same high : Bool) (row result : W) (others : R)
    (h : evaluate code 16 0 (init same high row others) = some result)
    (live : result ≠ 0xffffffff) : result ≤ row ∧ result < 2097152 := by
  rw [execute] at h
  split at h
  · rename_i gate
    have eq : selected high row = result := Option.some.inj h
    rw [← eq]
    have bound := lower_bound high row
    refine ⟨bound, ?_⟩
    have rowBound := gate.2
    rw [BitVec.le_def] at bound
    rw [BitVec.lt_def] at rowBound ⊢
    exact Nat.lt_of_le_of_lt bound rowBound
  · exact (live (Option.some.inj h).symm).elim

-- Negative controls distinguish the original non-strict contract from a
-- strengthened substitute, and show the executable mutation changes behavior.
theorem strict_is_not_original :
    evaluate code 16 0 (init true false 1 (fun _ => 0)) = some 1 ∧
      ¬ ((1 : W) < 1) := by decide

theorem changed_shift_changes_result :
    evaluate (code.set 4 0x45) 16 0 (init true false 0x100000 (fun _ => 0)) =
      some 0xffffffff ∧
    evaluate code 16 0 (init true false 0x100000 (fun _ => 0)) =
      some 0x100000 := by decide

#print axioms strict_is_not_original
#print axioms changed_shift_changes_result
#print axioms decode_exact
#print axioms execute
#print axioms execute_lower
#print axioms guarded_index
end RattleCaller
