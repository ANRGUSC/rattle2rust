import Backpressure
import LinkedData

/-! The linked RV32 UART routine. Only its 32-bit instructions and the
AUIPC/JALR caller pairs are in scope. Status reads consume nondeterministic
input words. FENCE is a no-op in the sequential, ordered I/O model. -/
namespace Paced

abbrev Word := BitVec 32
abbrev Log := List (Word × Word)

structure Bank where
  ra : Word
  t0 : Word
  t1 : Word
  t2 : Word
  others : Nat → Word

def read (r : Bank) : Nat → Word
  | 0 => 0
  | 1 => r.ra
  | 5 => r.t0
  | 6 => r.t1
  | 7 => r.t2
  | i => r.others i

def write (r : Bank) (d : Nat) (v : Word) : Bank :=
  match d with
  | 0 => r
  | 1 => { r with ra := v }
  | 5 => { r with t0 := v }
  | 6 => { r with t1 := v }
  | 7 => { r with t2 := v }
  | i => { r with others := fun j => if i = j then v else r.others j }

structure Cpu where
  pc : Nat
  regs : Bank
  samples : List Word
  stores : Log

inductive Op where
  | lui (d : Nat) (v : Word)
  | auipc (d : Nat) (v : Word)
  | addi (d s : Nat) (k : Word)
  | lw (d s : Nat) (k : Word)
  | srli (d s k : Nat)
  | andi (d s : Nat) (k : Word)
  | bgeu (s t : Nat) (offset : Word)
  | fence
  | sw (s t : Nat) (k : Word)
  | jalr (d s : Nat) (k : Word)
  deriving DecidableEq

def bits (w i n : Nat) := w >>> i &&& ((1 <<< n) - 1)

def sx (w width : Nat) : Word :=
  BitVec.signExtend 32 (BitVec.ofNat width w)

def fetch (pc : Nat) : Option Op := do
  guard (pc ≥ imageBase ∧ pc % 2 = 0)
  let i := pc - imageBase
  let a ← linkedImage[i]?
  let b ← linkedImage[i+1]?
  let c ← linkedImage[i+2]?
  let e ← linkedImage[i+3]?
  let w := a + b * 256 + c * 65536 + e * 16777216
  let d := bits w 7 5
  let s := bits w 15 5
  let t := bits w 20 5
  let imm := sx (bits w 20 12) 12
  let upper := BitVec.ofNat 32 (w &&& 0xfffff000)
  if w &&& 0x7f == 0x37 then return .lui d upper
  if w &&& 0x7f == 0x17 then return .auipc d upper
  if w &&& 0x707f == 0x13 then return .addi d s imm
  if w &&& 0x707f == 0x2003 then return .lw d s imm
  if w &&& 0xfe00707f == 0x5013 then return .srli d s t
  if w &&& 0x707f == 0x7013 then return .andi d s imm
  if w &&& 0x707f == 0x7063 then
    let offset := bits w 31 1 * 4096 + bits w 7 1 * 2048 +
                  bits w 25 6 * 32 + bits w 8 4 * 2
    return .bgeu s t (sx offset 13)
  if w == 0x0ff0000f then return .fence
  if w &&& 0x707f == 0x2023 then return .sw s t (sx (bits w 25 7 * 32 + d) 12)
  if w &&& 0x707f == 0x67 then return .jalr d s imm
  none

def target (v k : Word) := ((v+k) &&& 0xfffffffe).toNat

def step (state : Cpu) : Option Cpu := do
  let pc := state.pc
  let r := state.regs
  let next := { state with pc := pc+4 }
  let op ← fetch pc
  let put := fun d v => { next with regs := write r d v }
  match op with
  | .lui d v => return put d v
  | .auipc d v => return put d (BitVec.ofNat 32 pc + v)
  | .addi d s k => return put d (read r s + k)
  | .lw d s k =>
    guard (read r s + k = 0x6000001c)
    let h :: rest := state.samples | none
    return { (put d h) with samples := rest }
  | .srli d s k => return put d (read r s >>> k)
  | .andi d s k => return put d (read r s &&& k)
  | .bgeu s t offset =>
    return if read r t ≤ read r s then
      { state with pc := (BitVec.ofNat 32 pc + offset).toNat } else next
  | .fence => return next
  | .sw s t k => return { next with stores := state.stores ++ [(read r s + k, read r t)] }
  | .jalr d s k => return { (put d (BitVec.ofNat 32 (pc+4))) with pc := target (read r s) k }

def run : Nat → Cpu → Option Cpu
  | 0, s => some s
  | n+1, s => (step s).bind (run n)

theorem compose {i j s t u} (h : run i s = some t) (k : run j t = some u) :
    run (i+j) s = some u := by
  induction i generalizing s with
  | zero =>
    simp [run] at h
    subst t
    simpa using k
  | succ i ih =>
    rw [Nat.succ_add, run]
    rw [run] at h
    cases he : step s with
    | none => simp [he] at h
    | some v =>
      simp [he] at h
      exact ih h

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

open Backpressure (field)

def poll (r : Bank) (scratch : Word) (ss : List Word) (log : Log) : Cpu :=
  ⟨uartAddr+8, {r with t0 := 0x60000000, t1 := scratch, t2 := 128}, ss, log⟩

def done (r : Bank) (ready : Word) (ss : List Word) (log : Log) : Cpu :=
  ⟨target r.ra 0, {r with t0 := 0x60000000, t1 := field ready, t2 := 128},
    ss, log ++ [(0x60000000, r.others 10)]⟩

theorem instructions :
    fetch uartAddr = some (.lui 5 0x60000000) ∧
    fetch (uartAddr+4) = some (.addi 7 0 128) ∧
    fetch (uartAddr+8) = some (.lw 6 5 28) ∧
    fetch (uartAddr+12) = some (.srli 6 6 16) ∧
    fetch (uartAddr+16) = some (.andi 6 6 1023) ∧
    fetch (uartAddr+20) = some (.bgeu 6 7 (0xfffffff4)) ∧
    fetch (uartAddr+24) = some .fence ∧
    fetch (uartAddr+28) = some (.sw 5 10 0) ∧
    fetch (uartAddr+32) = some .fence ∧
    fetch (uartAddr+36) = some (.jalr 0 1 0) := by decide

theorem enter (r ss out) : run 2 ⟨uartAddr, r, ss, out⟩ = some (poll r r.t1 ss out) := by
  simp [run, step, instructions, poll, read, write, Nat.add_assoc]

theorem sample (r x v ss out) : run 4 (poll r x (v::ss) out) =
    some (if 128 ≤ field v then poll r (field v) ss out
          else {poll r (field v) ss out with pc := uartAddr+24}) := by
  have branch : (uartAddr + 4294967304) % 4294967296 = uartAddr+8 := by decide
  simp [run, step, instructions, poll, guard, read, write, Nat.add_assoc, field, branch]
  split
  · rename_i h
    exact (ite_eq_left h).symm
  · rename_i h
    exact (ite_eq_right h).symm

theorem commit (r v ss out) :
    run 4 {poll r (field v) ss out with pc := uartAddr+24} = some (done r v ss out) := by
  simp [run, step, instructions, poll, done, read, write, Nat.add_assoc]

theorem retries (r x busy ready rest out)
    (hb : ∀ v ∈ busy, 128 ≤ field v) (hr : ¬ 128 ≤ field ready) :
    run (busy.length * 4 + 8) (poll r x (busy ++ ready :: rest) out) =
      some (done r ready rest out) := by
  induction busy generalizing x with
  | nil =>
    have h := sample r x ready rest out
    rw [ite_eq_right hr] at h
    exact compose (i:=4) (j:=4) h (commit r ready rest out)
  | cons v vs ih =>
    have h := sample r x v (vs ++ ready :: rest) out
    rw [ite_eq_left (hb v (by simp))] at h
    rw [List.length_cons, show (vs.length + 1) * 4 + 8 = 4 + (vs.length * 4 + 8) by omega]
    exact compose h (ih (field v) (fun y hy => hb y (by simp [hy])))

theorem send (r busy ready rest out)
    (hb : ∀ v ∈ busy, 128 ≤ field v) (hr : ¬ 128 ≤ field ready) :
    run (busy.length * 4 + 10) ⟨uartAddr, r, busy ++ ready :: rest, out⟩ =
      some (done r ready rest out) := by
  rw [show busy.length * 4 + 10 = 2 + (busy.length * 4 + 8) by omega]
  exact compose (enter r _ _) (retries r r.t1 busy ready rest out hb hr)

def displacement (site : Nat) : Word :=
  BitVec.ofNat 32 uartAddr - BitVec.ofNat 32 site

abbrev pair (site : Nat) :=
  fetch site = some (.auipc 1 0) ∧
  fetch (site+4) = some (.jalr 1 1 (displacement site)) ∧
  target (BitVec.ofNat 32 site) (displacement site) = uartAddr ∧
  target (BitVec.ofNat 32 (site+8)) 0 = site+8

theorem links : callSites.length = 17 ∧ callSites.all (fun i => decide (pair i)) = true := by
  decide

def called (r : Bank) (site : Nat) : Bank := { r with ra := BitVec.ofNat 32 (site+8) }

theorem call (site : Nat) (link : pair site) (r ss out) :
    run 2 ⟨site, r, ss, out⟩ = some ⟨uartAddr, called r site, ss, out⟩ := by
  obtain ⟨h1,h2,h3,_⟩ := link
  simp [run, step, h1, h2, h3, write, read, called]

theorem transmit (site : Nat) (hs : site ∈ callSites) (r busy ready rest out)
    (hb : ∀ v ∈ busy, 128 ≤ field v) (hr : ¬ 128 ≤ field ready) :
    run (busy.length * 4 + 12) ⟨site, r, busy ++ ready :: rest, out⟩ =
      some {done (called r site) ready rest out with pc := site+8} := by
  have valid : pair site := of_decide_eq_true (List.all_eq_true.mp links.2 site hs)
  have h := compose (call site valid r (busy ++ ready :: rest) out)
                    (send (called r site) busy ready rest out hb hr)
  rw [show busy.length * 4 + 12 = 2 + (busy.length * 4 + 10) by omega]
  have hret := valid.2.2.2
  simp [done, called] at h ⊢
  rw [show target (BitVec.ofNat 32 (site+8)) 0#32 = site+8 from hret] at h
  exact h

-- One linked call implements a queue transition at the store. Occupancy
-- may have fallen since the final sample. The producer cannot lose room
-- to a competing writer under the single-producer assumption.
theorem refines (site : Nat) (hs : site ∈ callSites)
    (r : Bank) (busy : List Word) (ready : Word) (rest : List Word) (out : Log)
    (hb : ∀ v ∈ busy, 128 ≤ field v) (hr : ¬ 128 ≤ field ready)
    (payload sent q todo : List UInt8) (b : UInt8)
    (arg : r.others 10 = BitVec.ofNat 32 b.toNat)
    (fresh : q.length ≤ Backpressure.txCount ready.toNat)
    (inv : Backpressure.Good payload ⟨sent, q, b::todo⟩) :
    ∃ next, run (busy.length * 4 + 12) ⟨site, r, busy ++ ready :: rest, out⟩ = some next ∧
      next.pc = site+8 ∧ next.samples = rest ∧ next.regs.others = r.others ∧
      next.stores = out ++ [(0x60000000, BitVec.ofNat 32 b.toNat)] ∧
      Backpressure.Good payload ⟨sent, q ++ [b], todo⟩ := by
  refine ⟨_, transmit site hs r busy ready rest out hb hr, rfl, rfl, rfl, ?_, ?_⟩
  · simp [done, called, arg]
  · exact Backpressure.safe inv (Backpressure.store sent q b todo ready fresh hr)

#print axioms refines
#print axioms links
#print axioms sample
#print axioms send
#print axioms transmit
end Paced
