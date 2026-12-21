import Guard
import CallImage

/-! Execute the two actual callees in shape.elf up to a return or panic
    boundary. Register and stack values are modeled as 32-bit words. -/
open RattleCaller
namespace ShapeEdges
namespace CPU

structure State where
  pc : Nat
  r : R
  m : Mem

def putMem (m : Mem) (p v : W) : Mem := fun q => if q = p then v else m q

def step (s : State) : Option State := do
  let raw ← callFetch s.pc
  let short := bits raw 0 2 != 3
  let w := if short then bits raw 0 16 else raw
  let d := bits w 7 5
  let a := bits w 15 5
  let b := bits w 20 5
  let k := bits w 12 3
  let op := bits w 0 7
  let x := reg s.r a
  let y := reg s.r b
  let imm := BitVec.ofInt 32 (signed (bits w 20 12) 12)
  let next := s.pc + if short then 2 else 4
  let wr := fun (rd : Nat) (v : W) => some {s with pc := next, r := upd s.r rd v}
  let go := fun (pc : Nat) => some {s with pc}
  if short then
    let q := bits w 0 2
    let f := bits w 13 3
    let rs := bits w 2 5
    let i := BitVec.ofInt 32 (signed (bits w 12 1 * 32 + rs) 6)
    let ra := 8 + bits w 7 3
    let rd := 8 + bits w 2 3
    if q == 2 && f == 6 then
      let off := bits w 7 2 * 64 + bits w 9 4 * 4
      return {s with pc := next, m := putMem s.m (s.r 2 + BitVec.ofNat 32 off) (reg s.r rs)}
    if q == 2 && f == 2 && d != 0 then
      let off := bits w 2 2 * 64 + bits w 12 1 * 32 + bits w 4 3 * 4
      wr d (s.m (s.r 2 + BitVec.ofNat 32 off))
    else if q == 2 && f == 4 && d != 0 && rs != 0 then
      wr d ((if bits w 12 1 == 1 then s.r d else 0) + s.r rs)
    else if w == 0x8082 then go (target (s.r 1) 0)
    else if q == 0 && f == 2 then
      let off := bits w 5 1 * 64 + bits w 10 3 * 8 + bits w 6 1 * 4
      wr rd (s.m (s.r ra + BitVec.ofNat 32 off))
    else if q == 1 && f == 0 && d != 0 then wr d (s.r d + i)
    else if q == 1 && f == 2 && d != 0 then wr d i
    else if q == 1 && f == 3 && d == 2 then
      let off := bits w 12 1 * 512 + bits w 3 2 * 128 + bits w 5 1 * 64 +
        bits w 2 1 * 32 + bits w 6 1 * 16
      guard (off != 0)
      wr 2 (s.r 2 + BitVec.ofInt 32 (signed off 10))
    else if q == 2 && f == 0 && d != 0 && bits w 12 1 == 0 then wr d (s.r d <<< rs)
    else if q == 1 && f == 4 && bits w 10 2 == 2 then wr ra (s.r ra &&& i)
    else if q == 1 && f == 4 && bits w 12 1 == 0 then
      match bits w 10 2 with
      | 0 => wr ra (s.r ra >>> rs)
      | 1 => wr ra (BitVec.sshiftRight (s.r ra) rs)
      | 3 =>
        match bits w 5 2 with
        | 0 => wr ra (s.r ra - s.r rd)
        | 1 => wr ra (s.r ra ^^^ s.r rd)
        | 2 => wr ra (s.r ra ||| s.r rd)
        | _ => wr ra (s.r ra &&& s.r rd)
      | _ => none
    else if q == 1 && f == 5 then
      let off := bits w 12 1 * 2048 + bits w 8 1 * 1024 + bits w 9 2 * 256 +
        bits w 6 1 * 128 + bits w 7 1 * 64 + bits w 2 1 * 32 + bits w 11 1 * 16 +
        bits w 3 3 * 2
      go (rel s.pc (signed off 12)).toNat
    else if q == 1 && (f == 6 || f == 7) then
      go (if (s.r ra == 0) == (f == 6) then (rel s.pc (cBranch w)).toNat else next)
    else none
  else if op == 0x03 && k == 2 then wr d (s.m (x + imm))
  else if op == 0x03 && k == 4 then
    let p := x + imm
    wr d ((s.m (p &&& 0xfffffffc) >>> ((p.toNat % 4) * 8)) &&& 255)
  else if op == 0x13 && k == 4 then wr d (x ^^^ imm)
  else if op == 0x13 && k == 7 then wr d (x &&& imm)
  else if op == 0x13 && k == 5 && bits w 25 7 == 32 then wr d (BitVec.sshiftRight x b)
  else if op == 0x13 && k == 0 then wr d (x + imm)
  else if op == 0x13 && k == 1 && bits w 25 7 == 0 then wr d (x <<< b)
  else if op == 0x13 && k == 5 && bits w 25 7 == 0 then wr d (x >>> b)
  else if op == 0x33 && k == 0 && bits w 25 7 == 0 then wr d (x + y)
  else if op == 0x33 && k == 3 && bits w 25 7 == 0 then wr d (if x < y then 1 else 0)
  else if op == 0x33 && k == 4 && bits w 25 7 == 0 then wr d (x ^^^ y)
  else if op == 0x33 && k == 7 && bits w 25 7 == 0 then wr d (x &&& y)
  else if op == 0x33 && k == 0 && bits w 25 7 == 1 then wr d (x * y)
  else if op == 0x33 && k == 3 && bits w 25 7 == 1 then
    wr d (BitVec.ofNat 32 (x.toNat * y.toNat / 4294967296))
  else if op == 0x37 then wr d (BitVec.ofNat 32 (w &&& 0xfffff000))
  else if op == 0x17 then wr d (BitVec.ofNat 32 (s.pc + (w &&& 0xfffff000)))
  else if op == 0x67 && k == 0 then
    return {s with pc := target x (signed (bits w 20 12) 12),
                   r := upd s.r d (BitVec.ofNat 32 next)}
  else if op == 0x63 then
    let off := bits w 31 1 * 4096 + bits w 7 1 * 2048 + bits w 25 6 * 32 + bits w 8 4 * 2
    let taken ← match k with
      | 0 => some (x == y)
      | 1 => some (x != y)
      | 6 => some (decide (x < y))
      | 7 => some (decide (y ≤ x))
      | _ => none
    go (if taken then (rel s.pc (signed off 13)).toNat else next)
  else none

def run : Nat → State → Option State
  | 0, s => some s
  | n+1, s => step s >>= run n

def start (pc : Nat) (ra a0 a1 : W) (m : Mem) : State :=
  ⟨pc, fun i => match i with
    | 1 => ra | 2 => 0x3fcbe000 | 10 => a0 | 11 => a1 | _ => 0, m⟩

end CPU
open CPU
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

-- The capacity test 16 < 2^21 at the caller does not ensure that
-- an inconsistent Func with ninsts = 17 fits the 16-slot Rust array.
theorem words_bounds_panic :
    (CPU.run 38 (start 0x403800c4 0x403812a0 0x3fc80000 16
      (fun p => if p = 0x3fc80510 then 17 else 0))).map State.pc = some 0x40381a92 := by
  rfl

-- An invalid address discriminant takes the explicit panic branch.
theorem alone_key_panic :
    (CPU.run 25 (start 0x40381494 0x403812b2 0x3fc80000 0x3fc81000
      (fun p => if p = 0x3fc81000 then 0xffffffff else 0))).map State.pc = some 0x40381ace := by
  rfl

#print axioms words_bounds_panic
#print axioms alone_key_panic
end ShapeEdges
