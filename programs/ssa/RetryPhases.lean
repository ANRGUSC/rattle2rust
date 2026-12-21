import RetryCase

/-! The first successful connection is followed by disconnect, reconnect
and a second query loop. Both waits may be arbitrarily long. -/
namespace Retry.Phases
open IOProof
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

abbrev Point := Option (Pair State)

def consume (m : Model) : Point → List Nat → List Nat → Point
  | p, [], [] => p
  | some p, v::vs, c::cs =>
    match answer m p v with
    | none => none
    | some (r,q) => if r.code = c then consume m (some q) vs cs else none
  | _, _, _ => none

def view (m : Model) (p : Point) (vs : List Nat) : Option (List Nat) :=
  (p >>= toReturn m vs).map (List.map Request.code)

theorem splice {m : Model} {p q : Point} {vs cs tail out : List Nat}
    (prefixOk : consume m p vs cs = q) (suffixOk : view m q tail = some out) :
    view m p (vs ++ tail) = some (cs ++ out) := by
  subst q
  induction vs generalizing p cs with
  | nil =>
    cases cs with
    | nil => exact suffixOk
    | cons c cs => simp [consume,view] at suffixOk
  | cons v vs ih =>
    cases p with
    | none => simp [consume,view] at suffixOk
    | some p =>
      cases cs with
      | nil => simp [consume,view] at suffixOk
      | cons c cs =>
        cases atCall : answer m p v with
        | none => simp [consume,atCall,view] at suffixOk
        | some pair =>
          obtain ⟨r,t⟩ := pair
          by_cases code : r.code = c
          · simp [consume,atCall,code] at suffixOk
            have h := ih suffixOk
            simp [view,toReturn,atCall] at h ⊢
            cases last : toReturn m (vs ++ tail) t <;> simp [last] at h ⊢
            exact ⟨code,h⟩
          · simp [consume,atCall,code,view] at suffixOk

-- The existing entry prefix has twelve zero replies. Only this prefix is
-- fixed. Print results in either subsequent loop may vary at every attempt.
def initial := offline radio retryEntry
def connected := connect radio initial

-- d is the reply to disconnect (27). A positive reply triggers print (25)
-- with reply a. Reply b answers the following reconnect attempt (28).
def middle (d a b : Bool) : List Nat :=
  if d then [1,a.toNat,b.toNat] else [0,b.toNat]

def operations (d : Bool) : List Nat := if d then [27,25,28] else [27,28]

def second (d a b : Bool) : Point :=
  consume radio connected (middle d a b) (operations d)

def firstMiss (d a b : Bool) : Point := consume radio (second d a b) [0] [26]
def waiting (d a b : Bool) : Point := consume radio (firstMiss d a b) [0,0] [25,26]

-- A finite certificate over the actual image. The first missed query and
-- later misses can have different CPU states. The latter form a cycle.
theorem firstEdges : ∀ a : Bool,
    consume radio initial [a.toNat,0] [25,26] = initial ∧
    consume radio initial [a.toNat,1] [25,26] = connected := by native_decide

theorem secondEdges : ∀ d a b x : Bool,
    view radio (second d a b) [1] = some [26,0] ∧
    view radio (firstMiss d a b) [x.toNat,1] = some [25,26,0] ∧
    consume radio (firstMiss d a b) [x.toNat,0] [25,26] = waiting d a b ∧
    view radio (waiting d a b) [x.toNat,1] = some [25,26,0] ∧
    consume radio (waiting d a b) [x.toNat,0] [25,26] = waiting d a b := by native_decide

-- Each missed second query returns zero and prints once. The successful
-- query returns one and the next observation must be setup return (code 0).
def replies : List Bool → List Nat
  | [] => [1]
  | x::xs => 0 :: x.toNat :: replies xs

def codes : List Bool → List Nat
  | [] => [26,0]
  | _::xs => 26 :: 25 :: codes xs

theorem secondLoop (d a b : Bool) (xs : List Bool) :
    view radio (second d a b) (replies xs) = some (codes xs) := by
  have cycle (y : Bool) (ys : List Bool) :
      view radio (waiting d a b) (y.toNat::replies ys) = some (25::codes ys) := by
    induction ys generalizing y with
    | nil => exact (secondEdges d a b y).2.2.2.1
    | cons z zs ih => exact splice (secondEdges d a b y).2.2.2.2 (ih z)
  cases xs with
  | nil => exact (secondEdges d a b false).1
  | cons x xs =>
    refine splice (show consume radio (second d a b) [0] [26] = firstMiss d a b from rfl) ?_
    cases xs with
    | nil => exact (secondEdges d a b x).2.1
    | cons z zs => exact splice (secondEdges d a b x).2.2.1 (cycle z zs)

theorem positiveSuffix (d a b : Bool) (xs : List Bool) :
    view radio connected (middle d a b ++ replies xs) = some (operations d ++ codes xs) :=
  splice (show consume radio connected (middle d a b) (operations d) =
    second d a b from rfl) (secondLoop d a b xs)

theorem connectedReturns (n : Nat) (d a b : Bool) (xs : List Bool) :
    (connectedTrace radio (retryEntry+2*n) (middle d a b ++ replies xs)).map
        (List.map Request.code) = some (operations d ++ codes xs) := by
  rw [later_connection]
  exact positiveSuffix d a b xs

def before (last : Bool) : List Bool → List Nat
  | [] => [last.toNat,1]
  | x::xs => x.toNat :: 0 :: before last xs

def requests : List Bool → List Nat
  | [] => [25,26]
  | _::xs => 25 :: 26 :: requests xs

-- xs and ys independently specify every print reply during the two
-- disconnected periods. Their lengths are the numbers of negative query
-- replies. last is the print reply preceding the first positive query.
theorem twoWaits (xs ys : List Bool) (last d a b : Bool) :
    view radio initial (before last xs ++ (middle d a b ++ replies ys)) =
      some (requests xs ++ (operations d ++ codes ys)) := by
  induction xs with
  | nil =>
    exact splice (firstEdges last).2 (positiveSuffix d a b ys)
  | cons x xs ih =>
    have next := splice (firstEdges x).1 ih
    exact next

-- A rejected edge is sticky. Splitting at a validated prefix therefore
-- preserves every remaining step of both instruction interpreters.
@[simp] theorem noPoint (m : Model) (vs cs : List Nat) :
    consume m none vs cs = none := by cases vs <;> cases cs <;> rfl

theorem combine (m : Model) (p : Point) (vs cs tail out : List Nat)
    (size : vs.length = cs.length) :
    consume m p (vs ++ tail) (cs ++ out) =
      consume m (consume m p vs cs) tail out := by
  induction vs generalizing p cs with
  | nil =>
    cases cs <;> simp_all [consume]
  | cons v vs ih =>
    cases cs with
    | nil => simp at size
    | cons c cs =>
      simp only [List.length_cons,Nat.succ.injEq] at size
      cases p with
      | none => simp
      | some p =>
        cases h : answer m p v with
        | none => simp [consume,h]
        | some u =>
          by_cases code : u.1.code = c
          · simp [consume,h,code,ih _ cs size]
          · simp [consume,h,code]

def failed : List Bool → List Nat
  | [] => []
  | x::xs => x.toNat :: 0 :: failed xs

def polls : List Bool → List Nat
  | [] => []
  | _::xs => 25 :: 26 :: polls xs

theorem repeatMisses {m : Model} {p : Point}
    (stay : ∀ x : Bool, consume m p [x.toNat,0] [25,26] = p) (xs : List Bool) :
    consume m p (failed xs) (polls xs) = p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := combine m p [x.toNat,0] [25,26] (failed xs) (polls xs) rfl
    rw [stay,ih] at h
    exact h

theorem notDone {m : Model} {p : Point} {v : Nat} {vs out : List Nat}
    (live : view m p (v::vs) = some out) :
    p ≠ none ∧ view m p [] = none := by
  cases p with
  | none => simp [view] at live
  | some p =>
    refine ⟨by simp,?_⟩
    cases ha : observe m false p.1 with
    | none => simp [view,toReturn,ha]
    | some a =>
      cases hb : observe m true p.2 with
      | none => simp [view,toReturn,ha,hb]
      | some b =>
        by_cases done : a.request.code = 0
        · simp [view,toReturn,answer,ha,hb,done,guard] at live
          change none = some out at live
          contradiction
        · simp [view,toReturn,ha,hb,done,guard]

-- Every finite prefix is accepted, and the state at its end is not a
-- simultaneous setup return. This distinguishes endless polling from
-- exhausting interpreter fuel or failing to match device arguments.
def StillPolling (p : Point) (vs cs : List Nat) : Prop :=
  let q := consume radio p vs cs
  q ≠ none ∧ view radio q [] = none

theorem firstOffline (xs : List Bool) : StillPolling initial (failed xs) (polls xs) := by
  unfold StillPolling
  rw [repeatMisses (fun x => (firstEdges x).1)]
  have path := twoWaits [] [] false false false false
  exact notDone (v := 0) (vs := [1,0,0,1]) path

theorem secondOffline (d a b : Bool) (xs : List Bool) :
    StillPolling (second d a b) (0::failed xs) (26::polls xs) := by
  unfold StillPolling
  have h := combine radio (second d a b) [0] [26] (failed xs) (polls xs) rfl
  change consume radio _ (0::failed xs) (26::polls xs) =
    consume radio (firstMiss d a b) _ _ at h
  rw [h]
  cases xs with
  | nil => exact notDone (secondEdges d a b false).2.1
  | cons x xs =>
    have t := combine radio (firstMiss d a b) [x.toNat,0] [25,26] (failed xs) (polls xs) rfl
    rw [(secondEdges d a b x).2.2.1,repeatMisses (fun y => (secondEdges d a b y).2.2.2.2)] at t
    change consume radio (firstMiss d a b) (failed (x::xs)) (polls (x::xs)) = waiting d a b at t
    rw [t]
    exact notDone (secondEdges d a b false).2.2.2.1

theorem arrive (xs : List Bool) (last : Bool) :
    consume radio initial (before last xs) (requests xs) = connected := by
  induction xs with
  | nil => exact (firstEdges last).2
  | cons x xs ih =>
    have h := combine radio initial [x.toNat,0] [25,26] (before last xs) (requests xs) rfl
    rw [(firstEdges x).1,ih] at h
    exact h

theorem secondDisconnection (xs ys : List Bool) (last d a b : Bool) :
    StillPolling initial
      (before last xs ++ (middle d a b ++ (0::failed ys)))
      (requests xs ++ (operations d ++ (26::polls ys))) := by
  have len : (before last xs).length = (requests xs).length := by
    induction xs <;> simp_all [before,requests]
  have mid : (middle d a b).length = (operations d).length := by cases d <;> rfl
  unfold StillPolling
  rw [combine _ _ _ _ _ _ len,arrive,combine _ _ _ _ _ _ mid]
  exact secondOffline d a b ys

#print axioms splice
#print axioms twoWaits
#print axioms firstOffline
#print axioms secondDisconnection
end Retry.Phases
