import Button
import Outputs
import Segments

namespace Embedded
namespace Periodic

-- Indexing by phase allows finite closure checks to justify arbitrary runs.
structure Loop where
  size : Nat
  body : Cmd
  setup : Array Row
  mem : Nat → Array Nat
  calls : Nat → Array Row

def initFade : C3.Fade := ⟨0,5,by decide,by decide,by decide,by decide,by decide⟩

def fadeAt : Nat → C3.Fade
 | 0 => initFade
 | n+1 => C3.advance (fadeAt n)

def fade (soft : Bool) : Loop where
  size := 102
  body := if soft then software else single
  setup := if soft then #[#[613,5,5000,0]] else #[#[612,4,5000,0],#[612,5,5000,0]]
  mem i := let (v,d) := C3.project (fadeAt i)
           #[v,d] ++ Array.replicate 126 0
  calls i := let duty := (C3.original soft (fadeAt i) ()).2.head!
             #[if soft then #[614,5,duty,0] else #[615,0,duty,0],#[2,30,0,0]]

def sigma : Loop where
  size := 256
  body := delta
  setup := #[#[619,18,312500,0],#[620,18,0,0]]
  mem i := #[(C3.widen (BitVec.ofNat 8 i)).toNat] ++ Array.replicate 127 0
  calls i := #[#[620,18,(C3.deltaSource (BitVec.ofNat 8 i) ()).2.head!.toNat,0],#[2,100,0,0]]

def step (p : Loop) (i : Nat) (m : Array Nat) : Except String (Array Nat) :=
  advance (compiled 32) ⟨"periodic",2,p.body,#[]⟩ ⟨1,0,p.calls i⟩ m

def start (p : Loop) : Except String (Array Nat) :=
  advance (compiled 32) ⟨"periodic",2,p.body,#[]⟩ ⟨0,0,p.setup⟩ #[]

def agrees (s : Except String (Array Nat)) (m : Array Nat) : Bool :=
  match s with
  | .ok v => v == m
  | _ => false

theorem agreesOk (s m) (h : agrees s m = true) : s = .ok m := by
  cases s <;> simp [agrees] at h ⊢
  exact h

def valid (p : Loop) : Bool :=
  p.size > 0 && agrees (start p) (p.mem 0) &&
    (List.range p.size).all (fun i => agrees (step p i (p.mem i)) (p.mem ((i+1)%p.size)))

def run (p : Loop) : Nat → Except String (Array Nat)
  | 0 => start p
  | n+1 => do step p (n%p.size) (← run p n)

theorem repeatForever (p : Loop) (h : valid p = true) (n : Nat) :
    run p n = .ok (p.mem (n%p.size)) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  induction n with
  | zero => simpa [run] using agreesOk _ _ h.1.2
  | succ n ih =>
    have eq := agreesOk _ _ (h.2 _ (Nat.mod_lt n h.1.1))
    rw [run,ih]
    simpa [Nat.mod_add_mod] using eq

theorem both (b : Bool) (n : Nat) :
    run (fade b) n = .ok ((fade b).mem (n%102)) :=
  repeatForever _ (by cases b <;> native_decide) n

theorem sigmaRun (n : Nat) :
    run sigma n = .ok (sigma.mem (n%256)) :=
  repeatForever _ (by native_decide) n
#print axioms both
#print axioms sigmaRun
end Periodic
end Embedded
