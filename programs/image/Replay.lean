import Image
open Image Lean Embedded

def word (buf : ByteArray) (i : Nat) : Nat :=
  let j := i*4
  buf[j]!.toNat + 256*buf[j+1]!.toNat + 65536*buf[j+2]!.toNat + 16777216*buf[j+3]!.toNat

def checkImage (prog : Prog) (path : String) : IO Unit := do
  let t : Table ← IO.ofExcept (Json.parse (← IO.FS.readFile (path ++ ".json")) >>= fromJson?)
  let data ← IO.FS.readBinFile (path ++ ".bin")
  let expect ← IO.FS.readBinFile (path ++ ".frames")
  let count := word data 1
  let start := 2+2*t.size
  unless valid t && word data 0 == t.size && count > 0 &&
      data.size == 4*(start+33+131072) && expect.size == 4*(33*count+98304) do
    throw (IO.userError s!"{path}: layout or instruction")
  let mut mem := Array.mkEmpty (33+131072)
  for i in [:33+131072] do
    mem := mem.push (word data (start+i))
  let mut s : Machine := {mem}
  for j in [:count] do
    s ← IO.ofExcept (step prog (compiled 256) (translated t) s)
    for k in [:33] do
      unless s.mem[k]! == word expect (j*33+k) do
        throw (IO.userError s!"{path}: step {j} register {k}")
  for k in [:98304] do
    unless s.mem[33+32768+k]! == word expect (count*33+k) do
      throw (IO.userError s!"{path}: RAM word {k}")
  IO.println s!"{path} {count}"

def main (args : List String) : IO Unit := do
  let p : Prog ← IO.ofExcept (Json.parse (← IO.FS.readFile "build/images/step.json") >>= fromJson?)
  for path in args do checkImage p path
