import RV
open IOProof

def main (args : List String) : IO Unit := do
  for path in args do
    let some b := IOProof.read (← IO.FS.readFile path) | throw (IO.userError "invalid image")
    let some nodes := explore (observe b false) (observe b true) 50000 [start b] {} |
      throw (IO.userError s!"exploration failed: {path}")
    let mut edges := 0
    let mut codes : List Nat := []
    for (c,_) in nodes do
      let some a := observe b false c | throw (IO.userError "transition")
      edges := edges + a.request.replies.length
      if !codes.contains a.request.code then codes := a.request.code :: codes
    IO.println s!"{nodes.length} {edges} {codes.mergeSort}"
