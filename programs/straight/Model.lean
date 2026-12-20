import Segments
open Embedded
namespace Straight

-- A call in the normalized external ABI has two arguments. The second
-- argument is always zero in this fragment. SSA references are zero based.
inductive Arg where
  | const (value : Nat)
  | result (index : Nat)
deriving DecidableEq
abbrev Inst := Nat × Arg
abbrev Word := Fin 4294967296
abbrev Replies := Nat → Word

-- Supported source statements. The two nested println forms evaluate
-- their argument once before invoking the printing overload.
inductive Stmt where
  | beginPort (baud : Nat)
  | delay (ms : Nat)
  | touchBanner | touchValue
  | threadStart (autoStart : Bool)
  | beginCLI | networkInfo | roleBanner | roleValue | welcome | console

def spell : Stmt → String
  | .beginPort n => s!"Serial.begin({n});"
  | .delay n => s!"delay({n});"
  | .touchBanner => "Serial.println(\"ESP32 Touch Test\");"
  | .touchValue => "Serial.println(touchRead(T1));"
  | .threadStart true => "OThread.begin();"
  | .threadStart false => "OThread.begin(false);"
  | .beginCLI => "OThreadCLI.begin();"
  | .networkInfo => "OThread.otPrintNetworkInformation(Serial);"
  | .roleBanner => "Serial.print(\"Thread Node State: \");"
  | .roleValue => "Serial.println(OThread.otGetStringDeviceRole());"
  | .welcome => "Serial.println(\"OpenThread CLI started - type 'help' for a list of commands.\");"
  | .console => "OThreadCLI.startConsole(Serial);"

def cpp (name : String) (xs : List Stmt) : String :=
  "void " ++ name ++ "() {" ++ (if xs.isEmpty then "" else
     "\n" ++ String.join (xs.map fun x => "  " ++ spell x ++ "\n")) ++ "}\n"

def ops (i : Nat) : Stmt → List Inst
  | .beginPort n => [(1,.const n)]
  | .delay n => [(2,.const n)]
  | .touchBanner => [(810,.const 0)]
  | .touchValue => [(812,.const 1),(811,.result i)]
  | .threadStart b => [(847,.const (if b then 1 else 0))]
  | .beginCLI => [(848,.const 0)]
  | .networkInfo => [(849,.const 0)]
  | .roleBanner => [(837,.const 4)]
  | .roleValue => [(850,.const 0),(851,.result i)]
  | .welcome => [(837,.const 5)]
  | .console => [(852,.const 0)]

def denotation (xs : List Stmt) : List Inst :=
  xs.foldl (fun acc x => acc ++ ops acc.length x) []

def arg (r : Replies) : Arg → Nat
  | .const n => n
  | .result i => (r i).val

def trace (xs : List Inst) (r : Replies) : Array Row :=
  (xs.zipIdx.map fun ((op,x),i) => #[op,arg r x,0,(r i).val]).toArray

structure Program where
  setup : List Stmt
  loop : List Stmt
  port : Case

structure Input where
  boot : Bool
  replies : Replies

def event (p : Program) (x : Input) : Event :=
  ⟨if x.boot then 0 else 1,0,trace (denotation (if x.boot then p.setup else p.loop)) x.replies⟩

-- For these sketches only device state can change on a poll. A boot resets
-- the whole 128-word handler memory. Calls must all match, in order.
def reset (x : Input) (m : Array Nat) := if x.boot then Array.replicate 128 0 else m
def Equivalent (p : Program) := ∀ x m,
  advance (compiled 32) p.port (event p x) m = .ok (reset x m)

def run (p : Program) : List Input → Array Nat → Except String (List (Array Nat))
  | [],_ => .ok []
  | x::xs,m => do
    let t ← advance (compiled 32) p.port (event p x) m
    return t :: (← run p xs t)

def expected : List Input → Array Nat → List (Array Nat)
  | [],_ => []
  | x::xs,m => reset x m :: expected xs (reset x m)

theorem histories (p : Program) (h : Equivalent p) (xs : List Input) (m : Array Nat) :
    run p xs m = .ok (expected xs m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [run, h]
    change (do return reset x m :: (← run p xs (reset x m))) = _
    rw [ih]
    rfl

end Straight
