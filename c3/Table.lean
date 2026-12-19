import Outputs
open C3

def start : Fade := ⟨0,5,by decide,by decide,by decide,by decide,by decide⟩

-- Enumerate a complete orbit from the boot state in each control model.
def main : IO Unit := do
  for soft in [false,true] do
    let mut x := start
    for _ in [:102] do
      let (y,out) := original soft x ()
      IO.println s!"{out.head!} {(project y).1} {(project y).2}"
      x := y
    unless project x == project start do throw (IO.userError "fade orbit")
  let mut b : BitVec 8 := 0
  for _ in [:256] do
    let (y,out) := deltaSource b ()
    IO.println s!"{out.head!.toNat} {y.toNat} 0"
    b := y
  unless b == 0 do throw (IO.userError "delta orbit")
