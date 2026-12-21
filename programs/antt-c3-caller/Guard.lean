import Edges

/-! Earlier capacity check in is_parted. At the two external calls, model
    arbitrary caller-saved register results, preservation of callee-saved
    registers and SP, and normal return to the instruction after JALR. -/
open RattleCaller
namespace ShapeEdges

def prefixBytes : List Nat := [
  0x03, 0x24, 0x46, 0x08, 0x93, 0x55, 0x54, 0x01, 0xb9, 0xe9,
  0x03, 0x29, 0xc5, 0x00, 0xaa, 0x89, 0x4a, 0x85, 0xa2, 0x85,
  0x36, 0x8a, 0x97, 0xf0, 0xff, 0xff, 0xe7, 0x80, 0xc0, 0xe2,
  0x93, 0x74, 0x15, 0x00, 0x4e, 0x85, 0xd2, 0x85, 0x26, 0x86,
  0x97, 0x00, 0x00, 0x00, 0xe7, 0x80, 0xa0, 0x1e
]

-- Reuse the edge decoder. LW and ANDI here have the 32-bit I format.
inductive PrefixOp where
  | edge (i : Instruction)
  | lw (d s : Nat) (imm : Int)
  | andi (d s : Nat) (imm : Int)

def prefixFetch (pc : Nat) : Option (Nat × PrefixOp) := do
  guard (pc ≥ 0x40381282)
  let offset := pc - 0x40381282
  let x ← prefixBytes[offset]?
  let y ← prefixBytes[offset + 1]?
  let h := x + 256*y
  let w ← if h % 4 != 3 then pure h else do
    let z ← prefixBytes[offset + 2]?
    let u ← prefixBytes[offset + 3]?
    pure (h + 65536*z + 16777216*u)
  let rd := bits w 7 5
  let rs := bits w 15 5
  let imm := signed (bits w 20 12) 12
  if bits w 0 7 == 3 && bits w 12 3 == 2 then
    return (4, .lw rd rs imm)
  else if bits w 0 7 == 0x13 && bits w 12 3 == 7 then
    return (4, .andi rd rs imm)
  else
    let (size, i) ← decodeEdge w
    return (size, .edge i)

-- Ignore writes made by the abstract callee to SP and the saved GPRs.
-- Every other nonzero register is unconstrained after each call.
def abiReturn (before result : R) : R := fun i =>
  if i = 2 ∨ i = 8 ∨ i = 9 ∨ (18 ≤ i ∧ i ≤ 27) then before i else result i

inductive Call where
  | wordsBelow (func row link : W)
  | wasLoadedAlone (walk addr high link : W)

abbrev Trace := List Call × Boundary

def record (c : Call) (res : Option Trace) : Option Trace :=
  res.map fun (calls, b) => (c :: calls, b)

-- No memory read occurs between the calls. The memory visible to the
-- final stack loads is deliberately arbitrary and may differ from m.
def walk (words alone : R) (m after : Mem) : Nat → Nat → R → Option Trace
  | 0, _, _ => none
  | n+1, pc, r => do
    if pc == 0x403800c4 then
      return ← record (.wordsBelow (r 10) (r 11) (r 1))
        (walk words alone m after n (target (r 1) 0) (abiReturn r words))
    if pc == 0x40381494 then
      return ← record (.wasLoadedAlone (r 10) (r 11) (r 12) (r 1))
        (walk words alone m after n (target (r 1) 0) (abiReturn r alone))
    if pc == 0x403812b2 || pc == 0x403812e0 then
      return ([], ← run 24 pc r after)
    let (size, inst) ← prefixFetch pc
    let next := pc + size
    match inst with
    | .lw d s off =>
      walk words alone m after n next (upd r d (m (reg r s + BitVec.ofInt 32 off)))
    | .andi d s imm =>
      walk words alone m after n next (upd r d (reg r s &&& BitVec.ofInt 32 imm))
    | .edge (.core (.srli d s k)) =>
      walk words alone m after n next (upd r d (reg r s >>> k))
    | .edge (.core (.bnz s off)) =>
      walk words alone m after n (if reg r s != 0 then (rel pc off).toNat else next) r
    | .edge (.core (.mv d s)) => walk words alone m after n next (upd r d (reg r s))
    | .edge (.core (.auipc d off)) => walk words alone m after n next (upd r d (rel pc off))
    | .edge (.jalr d s off) =>
      walk words alone m after n (target (reg r s) off) (upd r d (BitVec.ofNat 32 next))
    | _ => none

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable (w a : R) (m f : Mem) (n : Nat) (r : R)

@[local simp] private theorem step1282 : walk w a m f (n+1) 0x40381282 r =
    walk w a m f n 0x40381286 (upd r 8 (m (r 12 + 132))) := by rfl
@[local simp] private theorem step1286 : walk w a m f (n+1) 0x40381286 r =
    walk w a m f n 0x4038128a (upd r 11 (r 8 >>> 21)) := by rfl
@[local simp] private theorem step128a : walk w a m f (n+1) 0x4038128a r =
    walk w a m f n (if r 11 != 0 then 0x403812e0 else 0x4038128c) r := by rfl
@[local simp] private theorem step128c : walk w a m f (n+1) 0x4038128c r =
    walk w a m f n 0x40381290 (upd r 18 (m (r 10 + 12))) := by rfl
@[local simp] private theorem step1290 : walk w a m f (n+1) 0x40381290 r =
    walk w a m f n 0x40381292 (upd r 19 (r 10)) := by rfl
@[local simp] private theorem step1292 : walk w a m f (n+1) 0x40381292 r =
    walk w a m f n 0x40381294 (upd r 10 (r 18)) := by rfl
@[local simp] private theorem step1294 : walk w a m f (n+1) 0x40381294 r =
    walk w a m f n 0x40381296 (upd r 11 (r 8)) := by rfl
@[local simp] private theorem step1296 : walk w a m f (n+1) 0x40381296 r =
    walk w a m f n 0x40381298 (upd r 20 (r 13)) := by rfl
@[local simp] private theorem step1298 : walk w a m f (n+1) 0x40381298 r =
    walk w a m f n 0x4038129c (upd r 1 0x40380298) := by rfl
@[local simp] private theorem step129c : walk w a m f (n+1) 0x4038129c r =
    walk w a m f n (target (r 1) (-468)) (upd r 1 0x403812a0) := by rfl
@[local simp] private theorem step12a0 : walk w a m f (n+1) 0x403812a0 r =
    walk w a m f n 0x403812a4 (upd r 9 (r 10 &&& 1)) := by rfl
@[local simp] private theorem step12a4 : walk w a m f (n+1) 0x403812a4 r =
    walk w a m f n 0x403812a6 (upd r 10 (r 19)) := by rfl
@[local simp] private theorem step12a6 : walk w a m f (n+1) 0x403812a6 r =
    walk w a m f n 0x403812a8 (upd r 11 (r 20)) := by rfl
@[local simp] private theorem step12a8 : walk w a m f (n+1) 0x403812a8 r =
    walk w a m f n 0x403812aa (upd r 12 (r 9)) := by rfl
@[local simp] private theorem step12aa : walk w a m f (n+1) 0x403812aa r =
    walk w a m f n 0x403812ae (upd r 1 0x403812aa) := by rfl
@[local simp] private theorem step12ae : walk w a m f (n+1) 0x403812ae r =
    walk w a m f n (target (r 1) 490) (upd r 1 0x403812b2) := by rfl

@[local simp] private theorem wordsCall : walk w a m f (n+1) 0x403800c4 r =
    record (.wordsBelow (r 10) (r 11) (r 1))
      (walk w a m f n (target (r 1) 0) (abiReturn r w)) := by
  rw [walk]
  simp

@[local simp] private theorem aloneCall : walk w a m f (n+1) 0x40381494 r =
    record (.wasLoadedAlone (r 10) (r 11) (r 12) (r 1))
      (walk w a m f n (target (r 1) 0) (abiReturn r a)) := by
  rw [walk]
  simp

@[local simp] private theorem endPrefix : walk w a m f (n+1) 0x403812b2 r =
    some ([], if r 10 = 0 then .partedExit 0 else
      .pair (r 18) (selected (r 9 != 0) (r 8)) (f (r 2 + 44)) (r 2 + 48)) := by
  rw [walk]
  simp [parted_execution]

@[local simp] private theorem rejectPrefix : walk w a m f (n+1) 0x403812e0 r =
    some ([], .partedExit (r 10)) := by rfl


@[local simp] private theorem toWords : target 0x40380298#32 (-468) = 0x403800c4 := by decide
@[local simp] private theorem toAlone : target 0x403812aa#32 490 = 0x40381494 := by decide
@[local simp] private theorem retWords : target 0x403812a0#32 0 = 0x403812a0 := by decide
@[local simp] private theorem retAlone : target 0x403812b2#32 0 = 0x403812b2 := by decide

private theorem capacity (row : W) : (row >>> 21) = 0#32 ↔ row < 2097152#32 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.lt_def]
  change row.toNat / 2097152 = 0 ↔ row.toNat < 2097152
  omega

theorem guarded_execution (r words alone : R) (m after : Mem) :
    walk words alone m after 19 0x40381282 r =
      some (if m (r 12 + 132) < 2097152 then
        ([.wordsBelow (m (r 10 + 12)) (m (r 12 + 132)) 0x403812a0,
          .wasLoadedAlone (r 10) (r 13) (words 10 &&& 1) 0x403812b2],
         if alone 10 = 0 then .partedExit 0 else
           .pair (m (r 10 + 12)) (selected ((words 10 &&& 1) != 0) (m (r 12 + 132)))
             (after (r 2 + 44)) (r 2 + 48))
      else ([], .partedExit (r 10))) := by
  by_cases b : m (r 12 + 132#32) < 2097152#32 <;>
    simp [upd, abiReturn, record, capacity, b]

def guarded (r words alone : R) (m after : Mem) : Option Boundary :=
  (walk words alone m after 19 0x40381282 r).map Prod.snd

theorem guarded_edge (r words alone : R) (m after : Mem) (func index ra sp : W)
    (h : guarded r words alone m after = some (.pair func index ra sp)) :
    index = selected ((words 10 &&& 1) != 0) (m (r 12 + 132)) ∧ m (r 12 + 132) < 2097152 := by
  unfold guarded at h
  rw [guarded_execution] at h
  split at h
  · rename_i bound
    split at h
    · cases h
    · cases h
      exact ⟨rfl, bound⟩
  · cases h

#print axioms guarded_execution
#print axioms guarded_edge
end ShapeEdges
