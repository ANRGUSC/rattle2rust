import CallCases

namespace ShapeEdges
open RattleCaller CPU

set_option maxRecDepth 120000
set_option maxHeartbeats 50000000

-- Entry and return observations at one JALR, followed by the matching
-- instruction stream through JR ra. Both runs include every nested call.
structure Return where
  entry : Nat
  link : W
  args : W × W × W
  back : Nat
  value : W
  preserved : Bool

def saved (r : R) := [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].map r

def observe (before after : State) : Return :=
  ⟨before.pc, before.r 1, (before.r 10, before.r 11, before.r 12),
    after.pc, after.r 10, saved before.r == saved after.r⟩

abbrev Verdict := Return × Return × Boundary

def executeCalls (c : Input) : Option Verdict := do
  let w ← CPU.run 10 c.initial
  let s ← CPU.run c.words w
  let a ← CPU.run 6 s
  let t ← CPU.run c.alone a
  let f ← CPU.run c.tail t
  let edge ← if f.pc == 0x40380d7e then
      some (Boundary.pair (f.r 10) (f.r 11) (f.r 1) (f.r 2))
    else if f.pc == 0x403812e0 then some (Boundary.partedExit (f.r 10)) else none
  return (observe w s, observe a t, edge)

def expectedCalls (c : Input) (n yes : W) : Verdict :=
  let r := c.initial.r
  let m := c.initial.m
  let row := m (r 12 + 132)
  let func := m (r 10 + 12)
  let high := n &&& 1
  (⟨0x403800c4, 0x403812a0, (func, row, r 12), 0x403812a0, n, true⟩,
   ⟨0x40381494, 0x403812b2, (r 10, r 13, high), 0x403812b2, yes, true⟩,
   if yes = 0 then .partedExit 0 else
     .pair func (selected (high != 0) row) (m (r 2 + 44)) (r 2 + 48))

-- Each of cases 1–10 reaches the guard twice. Case 0 bypasses the guard.
def results : List (W × W) :=
  [(0,1), (1,0), (0,0), (1,1)] ++
  (List.replicate 4 [(0,1), (1,0)]).flatten ++
  (List.replicate 4 [(0,0), (1,0)]).flatten

theorem closed_calls :
    inputs.length = 20 ∧ inputs.map executeCalls =
      (inputs.zip results).map (fun (c, n, yes) => some (expectedCalls c n yes)) := by
  exact ⟨rfl, rfl⟩

#print axioms closed_calls
end ShapeEdges
