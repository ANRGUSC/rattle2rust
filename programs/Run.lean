import Compile
open Embedded Lean

def main (args : List String) : IO Unit := do
 let mut count := 0
 for line in ← IO.FS.lines (args.headD "cases.jsonl") do
   let c : Case ← IO.ofExcept (Json.parse line >>= fromJson?)
   match replay c (compiled 50000) with
   | .error e => IO.println s!"FAIL {c.name} {e}"
   | .ok s =>
     count := count+1
     IO.println s!"PASS {c.name} {s.pos} {(toJson s.frames).compress}"
 if count != ((args[1]?).getD "100").toNat! then throw (IO.userError s!"passed {count}")
