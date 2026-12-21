import Meter

namespace Energy
set_option maxRecDepth 32000
set_option maxHeartbeats 300000

/-- Integer-register leaf semantics for this particular RV32IMC window. The
caller return PC is abstracted by the return marker. No loads or stores. -/
structure State where
  a0 : W
  a1 : W
  a2 : W
  a3 : W
  a4 : W
  a5 : W := 0
  a6 : W := 0
deriving Inhabited

def input (lo hi l r t scratch5 scratch6 : W) : State := ⟨lo,hi,l,r,t,scratch5,scratch6⟩
def output (s : State) : D := s.a1 ++ s.a0
def readLE (bytes : List Nat) (pc count : Nat) : Nat :=
  ((bytes.drop pc).take count).foldr (fun b tail => b+256*tail) 0

/-- Each admitted opcode includes its decoded register indices and immediate.
No other opcode has a successor. PC is a byte offset from energy_step. -/
def stepRV (bytes : List Nat) (pc : Nat) (s : State) : Option (Option Nat × State) := do
  guard (pc % 2 = 0 ∧ pc+2 ≤ bytes.length)
  let half := readLE bytes pc 2
  let width := if half % 4 = 3 then 4 else 2
  guard (pc+width ≤ bytes.length)
  let word := readLE bytes pc width
  let next := pc+width
  match word with
  | 0x6799 => return (some next, {s with a5 := 24576}) -- c.lui a5,6
  | 0x1a878793 => return (some next,{s with a5 := s.a5+424})
  | 0x02c7ea63 => return (some (if s.a5<s.a2 then pc+52 else next),s)
  | 0x02d7e863 => return (some (if s.a5<s.a3 then pc+48 else next),s)
  | 0xc1770813 => return (some next,{s with a6 := s.a4-1001})
  | 0xc1800793 => return (some next,{s with a5 := -1000})
  | 0x02f86263 => return (some (if s.a6<s.a5 then pc+36 else next),s)
  | 0x9636 => return (some next,{s with a2 := s.a2+s.a3})
  | 0x02e60633 => return (some next,{s with a2 := s.a2*s.a4})
  | 0x962a => return (some next,{s with a2 := s.a2+s.a0})
  | 0x00a63533 => return (some next,{s with a0 := if s.a2<s.a0 then 1 else 0})
  | 0x00a586b3 => return (some next,{s with a3 := s.a1+s.a0})
  | 0x00b6b5b3 => return (some next,{s with a1 := if s.a3<s.a1 then 1 else 0})
  | 0x8d6d => return (some next,{s with a0 := s.a0 &&& s.a1})
  | 0x40a005b3 => return (some next,{s with a1 := -s.a0})
  | 0x00c5e533 => return (some next,{s with a0 := s.a1 ||| s.a2})
  | 0x8dd5 => return (some next,{s with a1 := s.a1 ||| s.a3})
  | 0x8082 => return (none,s) -- c.jr ra
  | _ => none

inductive Runs (bytes : List Nat) : Nat → State → State → Prop where
  | done {pc s last} : stepRV bytes pc s = some (none,last) → Runs bytes pc s last
  | next {pc q s mid last} : stepRV bytes pc s = some (some q,mid) →
      Runs bytes q mid last → Runs bytes pc s last

def machine (bytes : List Nat) (lo hi l r t : W) (result : D) : Prop :=
  ∀ a5 a6, ∃ last, Runs bytes 0 (input lo hi l r t a5 a6) last ∧ output last = result

theorem runs_unique {bytes : List Nat} {pc : Nat} {s a b : State}
    (x : Runs bytes pc s a) (y : Runs bytes pc s b) : a = b := by
  induction x generalizing b with
  | done hx =>
    cases y with
    | done hy => rw [hx] at hy; cases hy; rfl
    | next hy _ => rw [hx] at hy; cases hy
  | next hx _ ih =>
    cases y with
    | done hy => rw [hx] at hy; cases hy
    | next hy rest => rw [hx] at hy; cases hy; exact ih rest

-- The packed window is independently extracted and authenticated against the
-- linked ELF by Elf.lean. These literal bytes also fix all control offsets.
def code : List Nat :=
  [0x99,0x67,0x93,0x87,0x87,0x1a,0x63,0xea,0xc7,0x02,0x63,0xe8,0xd7,0x02,
   0x13,0x08,0x77,0xc1,0x93,0x07,0x80,0xc1,0x63,0x62,0xf8,0x02,
   0x36,0x96,0x33,0x06,0xe6,0x02,0x2a,0x96,0x33,0x35,0xa6,0x00,
   0xb3,0x86,0xa5,0x00,0xb3,0xb5,0xb6,0x00,0x6d,0x8d,0xb3,0x05,0xa0,0x40,
   0x33,0xe5,0xc5,0x00,0xd5,0x8d,0x82,0x80]

theorem p0 (s : State) : stepRV code 0 s = some (some 2, {s with a5 := 24576}) := by rfl

theorem p2 (s : State) : stepRV code 2 s = some (some 6,{s with a5 := s.a5+424}) := by rfl

theorem p6 (s : State) : stepRV code 6 s = some (some (if s.a5<s.a2 then 58 else 10),s) := by rfl

theorem p10 (s : State) : stepRV code 10 s = some (some (if s.a5<s.a3 then 58 else 14),s) := by rfl

theorem p14 (s : State) : stepRV code 14 s = some (some 18,{s with a6 := s.a4-1001}) := by rfl

theorem p18 (s : State) : stepRV code 18 s = some (some 22,{s with a5 := -1000}) := by rfl

theorem p22 (s : State) : stepRV code 22 s = some (some (if s.a6<s.a5 then 58 else 26),s) := by rfl

theorem p26 (s : State) : stepRV code 26 s = some (some 28,{s with a2 := s.a2+s.a3}) := by rfl

theorem p28 (s : State) : stepRV code 28 s = some (some 32,{s with a2 := s.a2*s.a4}) := by rfl

theorem p32 (s : State) : stepRV code 32 s = some (some 34,{s with a2 := s.a2+s.a0}) := by rfl

theorem p34 (s : State) : stepRV code 34 s = some (some 38,{s with a0 := if s.a2<s.a0 then 1 else 0}) := by rfl

theorem p38 (s : State) : stepRV code 38 s = some (some 42,{s with a3 := s.a1+s.a0}) := by rfl

theorem p42 (s : State) : stepRV code 42 s = some (some 46,{s with a1 := if s.a3<s.a1 then 1 else 0}) := by rfl

theorem p46 (s : State) : stepRV code 46 s = some (some 48,{s with a0 := s.a0 &&& s.a1}) := by rfl

theorem p48 (s : State) : stepRV code 48 s = some (some 52,{s with a1 := -s.a0}) := by rfl

theorem p52 (s : State) : stepRV code 52 s = some (some 56,{s with a0 := s.a1 ||| s.a2}) := by rfl

theorem p56 (s : State) : stepRV code 56 s = some (some 58,{s with a1 := s.a1 ||| s.a3}) := by rfl

theorem p58 (s : State) : stepRV code 58 s = some (none,s) := by rfl

def rvHalves (lo hi a : W) : D :=
  let sum := a+lo
  let carry : W := if sum < lo then 1 else 0
  let high := hi+carry
  let over : W := if high < hi then 1 else 0
  let mask := -(carry &&& over)
  (mask ||| high) ++ (mask ||| sum)

theorem rvHalves_eq (lo hi a : W) : rvHalves lo hi a = halves lo hi a := by
  simp only [rvHalves, halves, BitVec.add_comm a lo, BitVec.or_comm]

theorem execute_code (lo hi l r t : W) :
    machine code lo hi l r t
      (if (25000 : W) < l ∨ (25000 : W) < r ∨ (t-1001) < (-1000 : W)
            then hi ++ lo else rvHalves lo hi (amount l r t)) := by
  intro a5 a6
  let s0 := input lo hi l r t a5 a6
  let s1 : State := {s0 with a5 := 24576}
  let s2 : State := {s1 with a5 := s1.a5+424}
  have h0 : stepRV code 0 s0 = some (some 2,s1) := p0 s0
  have h1 : stepRV code 2 s1 = some (some 6,s2) := p2 s1
  by_cases bad1 : (25000 : W) < l
  · have h2 : stepRV code 6 s2 = some (some 58,s2) := by
      rw [p6]
      change some (some (if (25000 : W)<l then 58 else 10),s2) = _
      rw [if_pos bad1]
    rw [if_pos (Or.inl bad1)]
    exact ⟨s2, .next h0 (.next h1 (.next h2 (.done (p58 s2)))), rfl⟩
  · have h2 : stepRV code 6 s2 = some (some 10,s2) := by
      rw [p6]
      change some (some (if (25000 : W)<l then 58 else 10),s2) = _
      rw [if_neg bad1]
    by_cases bad2 : (25000 : W) < r
    · have h3 : stepRV code 10 s2 = some (some 58,s2) := by
        rw [p10]
        change some (some (if (25000 : W)<r then 58 else 14),s2) = _
        rw [if_pos bad2]
      rw [if_pos (Or.inr (Or.inl bad2))]
      exact ⟨s2, .next h0 (.next h1 (.next h2 (.next h3 (.done (p58 s2))))), rfl⟩
    · have h3 : stepRV code 10 s2 = some (some 14,s2) := by
        rw [p10]
        change some (some (if (25000 : W)<r then 58 else 14),s2) = _
        rw [if_neg bad2]
      let s4 : State := {s2 with a6 := s2.a4-1001}
      let s5 : State := {s4 with a5 := -1000}
      have h4 : stepRV code 14 s2 = some (some 18,s4) := p14 s2
      have h5 : stepRV code 18 s4 = some (some 22,s5) := p18 s4
      by_cases bad3 : (t-1001) < (-1000 : W)
      · have h6 : stepRV code 22 s5 = some (some 58,s5) := by
          rw [p22]
          change some (some (if (t-1001) < (-1000 : W) then 58 else 26),s5) = _
          rw [if_pos bad3]
        rw [if_pos (Or.inr (Or.inr bad3))]
        exact ⟨s5, .next h0 (.next h1 (.next h2 (.next h3 (.next h4 (.next h5 (.next h6 (.done (p58 s5)))))))), rfl⟩
      · have h6 : stepRV code 22 s5 = some (some 26,s5) := by
          rw [p22]
          change some (some (if (t-1001) < (-1000 : W) then 58 else 26),s5) = _
          rw [if_neg bad3]
        have no : ¬((25000 : W) < l ∨ (25000 : W) < r ∨ (t-1001) < (-1000 : W)) := fun h => h.elim bad1 (fun h => h.elim bad2 bad3)
        rw [if_neg no]
        let s7 : State := {s5 with a2 := s5.a2+s5.a3}
        let s8 : State := {s7 with a2 := s7.a2*s7.a4}
        let s9 : State := {s8 with a2 := s8.a2+s8.a0}
        let s10 : State := {s9 with a0 := if s9.a2<s9.a0 then 1 else 0}
        let s11 : State := {s10 with a3 := s10.a1+s10.a0}
        let s12 : State := {s11 with a1 := if s11.a3<s11.a1 then 1 else 0}
        let s13 : State := {s12 with a0 := s12.a0 &&& s12.a1}
        let s14 : State := {s13 with a1 := -s13.a0}
        let s15 : State := {s14 with a0 := s14.a1 ||| s14.a2}
        let s16 : State := {s15 with a1 := s15.a1 ||| s15.a3}
        refine ⟨s16, ?_, ?_⟩
        exact .next h0 (.next h1 (.next h2 (.next h3 (.next h4 (.next h5 (.next h6
          (.next (p26 s5) (.next (p28 s7) (.next (p32 s8) (.next (p34 s9)
          (.next (p38 s10) (.next (p42 s11) (.next (p46 s12) (.next (p48 s13)
          (.next (p52 s14) (.next (p56 s15) (.done (p58 s16))))))))))))))))))
        rfl

theorem machine_source (lo hi l r t : W) :
    machine code lo hi l r t (sourceStep (hi ++ lo) l r t) := by
  have ex := execute_code lo hi l r t
  rw [rvHalves_eq, halves_correct] at ex
  have g := guard_correct l r t
  by_cases h : valid l r t
  · have no : ¬((25000 : W) < l ∨ (25000 : W) < r ∨ (t-1001) < (-1000 : W)) := by
      intro bad
      rw [if_pos bad] at g
      simp [h] at g
    rw [if_neg no] at ex
    unfold sourceStep
    rw [if_pos h]
    exact ex
  · have bad : (25000 : W) < l ∨ (25000 : W) < r ∨ (t-1001) < (-1000 : W) :=
      Classical.byContradiction (fun no => by rw [if_neg no] at g; simp [h] at g)
    rw [if_pos bad] at ex
    unfold sourceStep
    rw [if_neg h]
    exact ex

#print axioms runs_unique
#print axioms execute_code
#print axioms machine_source
end Energy
