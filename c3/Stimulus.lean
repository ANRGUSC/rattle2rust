import Preemption
open C3

-- Same input batches as the hardware fixture. Reconstruct the observations
-- from the reference FIFO, including loss and the empty third poll.
def main : IO Unit := do
  let mut s := empty
  let mut delivered := 0
  let mut round := 0
  for n in [5,40,0] do
    round := round + 1
    let xs := ((List.range n).map fun i => Action.interrupt (i%2 == 1)) ++
      List.replicate 32 Action.consume ++ [.check]
    let (t,out) := run refStep s xs
    delivered := delivered + edges (history s xs)
    for (pin,count) in out do
      IO.println s!"R2R button {pin-16} {count}"
    let w := encode t.program
    IO.println s!"R2R sample {round} {delivered} {t.drops} {w.a} {w.b} {w.x} {w.y}"
    s := t
