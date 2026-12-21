import Machine

namespace Energy
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

open Lean in
elab "meter_elf" : term => do
  let data := (← IO.FS.readBinFile "firmware.elf").data.toList
  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))
def file : List Nat := meter_elf
-- Address inserted by verifier.
def codeAddress : Nat := 0

def selectCode (bytes : List Nat) (address : Nat) : Option (List Nat) := do
  let u := readLE bytes
  guard (bytes.length ≥ 84 ∧ u 0 4 = 0x464c457f ∧ u 4 3 = 0x010101)
  guard (u 16 2 = 2 ∧ u 18 2 = 243 ∧ u 42 2 = 32 ∧ u 44 2 = 2)
  let ph := u 28 4
  guard (ph = 52 ∧ u ph 4 = 1)
  let off := u (ph+4) 4
  let base := u (ph+8) 4
  let size := u (ph+16) 4
  guard (base = u (ph+12) 4 ∧ base = u 24 4 ∧ 0x40380000 ≤ base)
  guard (u (ph+20) 4 = size ∧ u (ph+24) 4 = 5 ∧ off+size ≤ bytes.length)
  guard (base+size ≤ 0x403c0000 ∧ base ≤ address ∧ address+60 ≤ base+size)
  return (bytes.drop (off+address-base)).take 60

def installed (bytes : List Nat) (address : Nat) (lo hi l r t : W) (result : D) : Prop :=
  ∃ instructions, selectCode bytes address = some instructions ∧
    machine instructions lo hi l r t result

theorem loaded : selectCode file codeAddress = some code := by rfl

/-- Universal verification of the linked energy_step leaf through RV32 machine code. -/
theorem linked_step (lo hi l r t : W) :
    installed file codeAddress lo hi l r t (sourceStep (hi ++ lo) l r t) :=
  ⟨code, loaded, machine_source lo hi l r t⟩

theorem linked_energy (lo hi l r t : W) (result : D) :
    installed file codeAddress lo hi l r t result ↔
      result.toNat = specification (hi ++ lo).toNat l r t := by
  constructor
  · intro h
    obtain ⟨bytes,hb,exec⟩ := h
    obtain ⟨last,run,hr⟩ := exec 0 0
    rw [loaded] at hb
    cases hb
    obtain ⟨expected,run',he⟩ := machine_source lo hi l r t 0 0
    have same := runs_unique run run'
    rw [← hr, same, he, source_correct]
  · intro h
    have eq : result = sourceStep (hi ++ lo) l r t :=
      BitVec.eq_of_toNat_eq (h.trans (source_correct _ _ _ _).symm)
    rw [eq]
    exact linked_step lo hi l r t

def lowWord (t : D) : W := t.extractLsb' 0 32
def highWord (t : D) : W := t.extractLsb' 32 32

theorem joinWords (t : D) : highWord t ++ lowWord t = t := by
  unfold highWord lowWord
  have h := BitVec.eq_extractLsb'_append_extractLsb' t 32 (by decide)
  exact h.symm

inductive StreamExec : D → List Reading → D → Prop where
  | nil (t) : StreamExec t [] t
  | cons {t x xs next last} :
      installed file codeAddress (lowWord t) (highWord t) x.left x.right x.millis next →
      StreamExec next xs last → StreamExec t (x::xs) last

theorem run_stream (t : D) (xs : List Reading) : StreamExec t xs (xs.foldl step t) := by
  induction xs generalizing t with
  | nil => exact .nil t
  | cons x xs ih =>
    apply StreamExec.cons (next := step t x) _ (ih _)
    have h := linked_step (lowWord t) (highWord t) x.left x.right x.millis
    rw [joinWords] at h
    exact h

theorem stream_unique {t : D} {xs : List Reading} {result : D}
    (h : StreamExec t xs result) : result = xs.foldl step t := by
  induction h with
  | nil => rfl
  | @cons t x xs next last run tail ih =>
    have h := (linked_energy _ _ _ _ _ _).mp run
    rw [joinWords, ← source_correct] at h
    have e : next = step t x := BitVec.eq_of_toNat_eq h
    rw [ih, e]
    rfl

theorem stream_energy (t : D) (xs : List Reading) (result : D) :
    StreamExec t xs result ↔ result.toNat = min limit (t.toNat + (xs.map value).sum) := by
  constructor
  · intro h
    rw [stream_unique h, stream]
  · intro h
    have eq : result = xs.foldl step t := BitVec.eq_of_toNat_eq (h.trans (stream t xs).symm)
    rw [eq]
    exact run_stream t xs

#print axioms loaded
#print axioms linked_step
#print axioms linked_energy
#print axioms run_stream
#print axioms stream_unique
#print axioms stream_energy
end Energy
