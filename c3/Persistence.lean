import Std
namespace C3.Counter

-- One invocation of setup. Model resets around a successful atomic put.
inductive Cut where
  | beforePrint | afterPrint | afterCommit
deriving DecidableEq

abbrev Store := Option UInt32

def source (s : Store) (c : Cut) : Store × List UInt32 :=
  let n := s.getD 0 + 1
  match c with
  | .beforePrint => (s, [])
  | .afterPrint => (s, [n])
  | .afterCommit => (some n, [n])

-- Device operations 20 (read), 3 (report), 21 (put).
def device (s : Store) (c : Cut) : Store × List UInt32 :=
  let n := UInt32.ofBitVec ((s.getD 0).toBitVec + 1)
  let out := if c == .beforePrint then [] else [n]
  (if c == .afterCommit then some n else s, out)

def boots (step : Store → Cut → Store × List UInt32) (s : Store) :
    List Cut → Store × List UInt32
  | [] => (s,[])
  | c::cs =>
    let (t, log) := step s c
    let (u, rest) := boots step t cs
    (u, log ++ rest)

theorem correspondence (s : Store) (cs : List Cut) :
    boots source s cs = boots device s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    have h : source s c = device s c := by cases c <;> rfl
    simp only [boots,h,ih]

def commits : List Cut → Nat
  | [] => 0
  | .afterCommit :: cs => 1 + commits cs
  | _ :: cs => commits cs

theorem durable (s : Store) (cs : List Cut) :
    (boots device s cs).1.getD 0 = s.getD 0 + UInt32.ofNat (commits cs) := by
  rw [← correspondence]
  induction cs generalizing s with
  | nil => simp [boots,commits]
  | cons c cs ih =>
    cases c <;> simp [boots,source,commits,ih, UInt32.ofNat_add, UInt32.add_assoc]

theorem duplicate :
    boots device none [.afterPrint,.afterCommit] = (some 1,[1,1]) := by decide +kernel

#print axioms correspondence
#print axioms durable
#print axioms duplicate
end C3.Counter
