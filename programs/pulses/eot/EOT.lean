import Init

/-! Frozen second-cohort case 3. Model only the source forms used by this
sketch and the synchronous operations of programs/pulses/device.cpp. -/
namespace EOT

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Word := BitVec 32
abbrev Request := Nat × Nat × Nat
structure Action where
  call : Request
  onZero : Option Request := none
  deriving DecidableEq

def emit (code x y : Nat) : Action := ⟨(code,x,y),none⟩

-- The adapter uses the low byte of each character. These formats and
-- messages are ASCII. The host also checks for distinct strings colliding.
def tag (s : String) : Nat := s.toList.foldl
  (fun n c => ((n ^^^ c.toNat) * 16777619) % 4294967296) 2166136261

-- Each nonterminal global symbol has two equal halves.
abbrev Symbol := Nat × Nat
def data : List Symbol := List.replicate 8 (25000,1) ++ List.replicate 8 (25000,0)

inductive Stmt where
  | beginPort (baud : Nat)
  | line (s : String)
  | flush
  | init (pin hz : Nat) (err : String)
  | eot (pin level : Nat)
  | initial (level pin : Nat)
  | showLevel (msg : String) (pin level : Nat)
  | delay (time : Nat)
  | showPin (msg : String) (pin : Nat)
  | submit (pin dropLast : Nat) (err : String)

def setup : List Stmt := [
  .beginPort 115200, .line "Starting Blink testing...", .flush,
  .init 2 400000 "===> rmtInit Error!", .eot 2 1, .initial 1 2,
  .showLevel "\nLED GPIO%d start in the initial level %s\n" 2 1, .delay 1000,
  .showPin "\nLED GPIO%d Blinks 1 second HIGH - 1 second LOW.\n" 2,
  .submit 2 2 "===> rmtWrite Blink 1s Error!",
  .showLevel "\nLED GPIO%d goes to the EOT level %s\n" 2 1]

def quoted (s : String) := "\"" ++ String.ofList (s.toList.flatMap fun c =>
  if c = '\n' then ['\\','n'] else [c]) ++ "\""
def onFailure (call err : String) :=
  "if (!" ++ call ++ ") {\n    Serial.println(" ++ quoted err ++ ");\n  }"

def spell : Stmt → String
  | .beginPort n => s!"Serial.begin({n});"
  | .line s => s!"Serial.println({quoted s});"
  | .flush => "Serial.flush();"
  | .init p hz err => onFailure s!"rmtInit({p}, RMT_TX_MODE, RMT_MEM_NUM_BLOCKS_1, {hz})" err
  | .eot p l => s!"rmtSetEOT({p}, {l});"
  | .initial l p =>
    "rmt_data_t initStateSetup_rmt_data[] = {{1, " ++ toString l ++ ", 0, 0}};\n  " ++
    s!"rmtWrite({p}, initStateSetup_rmt_data, RMT_SYMBOLS_OF(initStateSetup_rmt_data), RMT_WAIT_FOR_EVER);"
  | .showLevel s p l => s!"Serial.printf({quoted s}, {p}, {l} == 0 ? \"LOW\" : \"HIGH\");"
  | .delay n => s!"delay({n});"
  | .showPin s p => s!"Serial.printf({quoted s}, {p});"
  | .submit p k err => onFailure
    s!"rmtWrite({p}, blink_1s_rmt_data, RMT_SYMBOLS_OF(blink_1s_rmt_data) - {k}, RMT_WAIT_FOR_EVER)" err

def arrayEntry (d : Symbol) : String :=
  let half := s!"    {d.1},\n    {d.2},\n"
  "  {\n" ++ half ++ half ++ "  },\n"

def cpp :=
  "rmt_data_t blink_1s_rmt_data[] = {\n" ++ String.join (data.map arrayEntry) ++
  "  {0, 0, 0, 0}\n};\nvoid setup() {\n" ++
  String.join (setup.map fun s => "  " ++ spell s ++ "\n") ++ "}\nvoid loop() {}\n"

def pack (d l : Nat) := d + 32768*l
def packet (d : Symbol) := emit 973 (pack d.1 d.2) (pack d.1 d.2)
def submitted (dropLast : Nat) := (data ++ [(0,0)]).take (data.length + 1 - dropLast)

def effects : Stmt → List Action
  | .beginPort baud => [emit 1 baud 0]
  | .line s => [emit 960 (tag s) 0]
  | .flush => [emit 961 0 0]
  | .init p hz err => [⟨(970,p,hz),some (960,tag err,0)⟩]
  | .eot p l => [emit 971 p l]
  | .initial l p => [emit 972 p 1, emit 973 (pack 1 l) 0, emit 974 p 4294967295]
  | .showLevel s p l => [emit 963 (tag s) p, emit 964 (tag (if l = 0 then "LOW" else "HIGH")) 0]
  | .delay n => [emit 2 n 0]
  | .showPin s p => [emit 962 (tag s) p]
  | .submit p k err =>
    let xs := submitted k
    [emit 972 p xs.length] ++ xs.map packet ++ [⟨(974,p,4294967295),some (960,tag err,0)⟩]

def source := setup.flatMap effects

-- Independent structured reading of the literal Rattle calls.
def port : List Action := [
  emit 1 115200 0, emit 960 921288351 0, emit 961 0 0,
  ⟨(970,2,400000),some (960,393075566,0)⟩, emit 971 2 1, emit 972 2 1,
  emit 973 32769 0, emit 974 2 4294967295, emit 963 908334952 2, emit 964 2066738941 0,
  emit 2 1000 0, emit 962 628119130 2, emit 972 2 15] ++
  List.replicate 8 (emit 973 57768 57768) ++ List.replicate 7 (emit 973 25000 25000) ++ [
  ⟨(974,2,4294967295),some (960,2835152329,0)⟩, emit 963 970888476 2, emit 964 2066738941 0]

def invoke (r : Request) := s!"io({r.1},{r.2.1},{r.2.2})"
def instruction (a : Action) :=
  match a.onZero with
  | none => "    " ++ invoke a.call ++ ";\n"
  | some msg => "    if " ++ invoke a.call ++ " == 0 {\n        " ++ invoke msg ++ ";\n    }\n"

def rattle :=
  "fn call_setup(s: &mut [u32],io: fn(u32,u32,u32) -> u32) {\n" ++
  String.join (port.map instruction) ++ "}\n" ++
  "fn call_loop(s: &mut [u32],io: fn(u32,u32,u32) -> u32) {}\n" ++
  "pub fn program(s: &mut [u32], event: u32, arg: u32, io: fn(u32,u32,u32) -> u32) {\n" ++
  "    if event == 0 { call_setup(s,io); } else if event == 1 { call_loop(s,io); }\n}\n"

theorem exactCpp : cpp = (include_str "input.cpp") := by decide
theorem exactPort : rattle = (include_str "program.rt") := by decide
theorem actions : source = port := by decide
theorem counts : submitted 2 = List.replicate 8 (25000,1) ++ List.replicate 7 (25000,0) ∧
    (submitted 2).all (fun x => x.1 < 32768 && x.2 < 2) = true := by decide

#print axioms exactCpp
#print axioms exactPort
#print axioms actions
#print axioms counts
end EOT
