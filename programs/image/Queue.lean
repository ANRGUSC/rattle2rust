import Fifo
import Observed
open OpenApp QueueModel Image Lean

namespace QueueDemo

structure Setup where
  handle : Nat
  initial : Array (Array Nat)
deriving FromJson

structure Test where
  bytes : Nat
  seed : Nat
  quantum : Nat
  messages : List Bytes
  visible : List Bytes
  left : Nat
deriving FromJson

def frame (pc sp : Nat) : Array Nat :=
  ((Array.replicate 33 0).set! 32 pc).set! 2 sp

def byte (m : Array Nat) (addr : Nat) : Nat :=
  (m[addr/4]! >>> (8*(addr%4))) &&& 255

def writeBytes (m : Array Nat) (addr : Nat) (msg : Bytes) : Array Nat := Id.run do
  let mut mem := m
  let mut j := addr
  for b in msg do
    let sh := 8*(j%4)
    let w := (mem[j/4]! &&& (4294967295 - (255 <<< sh))) ||| (b <<< sh)
    mem := mem.set! (j/4) w
    j := j+1
  return mem

def readBytes (m : Array Nat) (addr len : Nat) : Bytes :=
  (List.range len).map (fun j => byte m (addr+j))

def tag : Nat := 0x3b000

-- Use real ABI registers. The queue itself is an atomic service, and a blocked
-- receive leaves the PC at the service entry until a later tick succeeds.
def queueHost (a : App) : ABI := fun id name s => do
  let r := s.threads[id]!
  let x := r[10]!
  let y := r[11]!
  let z := r[12]!
  let d := s.device
  let ret := fun (n : Nat) (change : Change) =>
    Reply.mk (s.threads.set! id ((r.set! 10 n).set! 32 r[1]!)) s.mem change
  match name with
  | "_ZN14HardwareSerial5beginEmmaabmh" =>
    unless y == 115200 && id == 0 do throw "UART"
    return ret 0 .same
  | "xQueueGenericCreate" =>
    unless x == 10 && y == 65 && z == 0 do throw "queue layout"
    return ret tag .same
  | "xTaskCreatePinnedToCore" =>
    let j := s.threads.size
    let task := if j == 1 then "_Z17TaskWriteToSerialPv" else "_Z18TaskReadFromSerialPv"
    unless j ≤ 2 && a.entries.any (fun e => e.pc == x && e.name == task) &&
      z == 2048 && r[14]! == 3-j do throw "task parameters"
    let t := ret 1 .same
    return {t with threads := t.threads.push (frame x (524288-j*16384))}
  | "uxQueueSpacesAvailable" =>
    unless x == tag do throw "space"
    return ret (10-d.fifo.length) .same
  | "_ZN14HardwareSerial9availableEv" => return ret d.uart.length .same
  | "_ZN14HardwareSerial4readEv" =>
    let b::_ := d.uart | throw "empty read"
    return ret b .read
  | "delay" =>
    unless id == 2 && x == 100 do throw "delay"
    return ret 0 .idle
  | "xQueueGenericSend" =>
    unless id == 2 && x == tag && y ≥ 0x60000 && y+65 ≤ 0x80000 &&
      z == 0 && r[13]! == 0 && d.fifo.length < 10 do throw "send"
    let m := readBytes s.mem y 65
    let n := m[64]!
    unless n > 0 && n ≤ 63 && m[n]! == 0 do throw "bad length or terminator"
    return ret 1 (.send m)
  | "xQueueReceive" =>
    unless id == 1 && x == tag && y ≥ 0x60000 && y+65 ≤ 0x80000 &&
        z == 4294967295 do throw "receive"
    let msg::_ := d.fifo | return ⟨s.threads, s.mem, .wait⟩
    return {ret 1 .receive with mem := writeBytes s.mem y msg}
  | "_ZN5Print6printfEPKcz" =>
    if id == 0 && z == 63 then return ret 0 .same
    let ptr := r[13]!
    unless id == 1 && z ≤ 63 && ptr ≥ 0x60000 && ptr+65 ≤ 0x80000 &&
      byte s.mem (ptr+z) == 0 do throw "echo"
    return ret 0 (.echo (z :: (readBytes s.mem ptr z).takeWhile (· != 0)))
  | _ => throw ("unknown " ++ name)

def payload (m : Bytes) := m.take m[64]!

def trial (a : App) (p : Prog) (init : Setup) (test : Test) :
    Except String (Array Nat) := do
  let some m := expand 131072 init.initial | throw "initial memory"
  let some entry := a.entries.find? (·.name == "_Z5setupv") | throw "setup"
  let uart := (List.range test.bytes).map (fun i => (test.seed+i)%256)
  let mut s : World Device := ⟨#[frame entry.pc 524288],m,{uart}⟩
  let mut count := 0
  for _ in [:128] do
    if s.threads[0]![32]! == 0 then break
    s ← tick a (lowered a p 256) (service (queueHost a)) () 0 s
    count := count + 1
  unless s.threads.size == 3 && s.threads[0]![32]! == 0 && s.mem[init.handle/4]! == tag do
    throw "setup incomplete"
  let mut switches := 0
  for i in [:16000] do
    let id := 1 + (i / test.quantum)%2
    if i % test.quantum == 0 then switches := switches+1
    let engine := if i%3 == 0 then direct a p 256 else lowered a p 256
    s ← tick a engine (service (queueHost a)) () id s
    count := count+1
    if s.device.idle && s.device.fifo.isEmpty &&
        s.device.echoes.length == s.device.sent.length then break
  let d := s.device
  unless d.idle && d.sent == d.received && d.fifo.isEmpty &&
      d.sent.map payload == test.messages && d.echoes == test.visible &&
      d.uart.length == test.left && d.peak ≤ 10 && d.blocked > 0 do
    throw s!"mismatch {test.bytes}, {test.quantum}: {d.sent.length}, {d.echoes.length}, {d.uart.length}"
  return #[count,switches,d.peak,d.blocked,d.echoes.length]

def run (app prog start tests : String) : Except String (Array (Array Nat)) := do
  let a : App ← Json.parse app >>= fromJson?
  let p : Prog ← Json.parse prog >>= fromJson?
  let init : Setup ← Json.parse start >>= fromJson?
  let cases : Array Test ← Json.parse tests >>= fromJson?
  unless audited a && cases.size > 0 do throw "bad input"
  cases.mapM (trial a p init)

end QueueDemo
