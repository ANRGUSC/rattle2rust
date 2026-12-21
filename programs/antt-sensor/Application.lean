import SourceSemantics
import ElfImage

namespace Weighted.Loop.Application
open Rattle
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option autoImplicit false

/-- The same two files, in the same order, as the upstream library target. -/
def source : String := text ++ (include_str "application/stream.rt")

inductive Field where
  | left | right | ticks

def Field.read (s : Reading) : Field → Word
  | .left => s.left
  | .right => s.right
  | .ticks => s.ticks

structure App where
  functions : Program
  x : Field
  y : Field
  z : Field

namespace Grammar
open Rattle.Syntax
def field : Parser Field := do
  literal "sample."
  (literal "left" *> pure Field.left) <|>
    (literal "right" *> pure Field.right) <|>
    (literal "ticks" *> pure Field.ticks)

/-- Recognize a single slice fold. Every call, argument, binding and assignment
    is consumed. The arguments to weighted are decoded as projections. -/
def app : Parser App := do
  let p ← program
  literal "\npub struct Reading {\n    pub left: u32,\n    pub right: u32,\n    pub ticks: u32,\n}\n"
  literal "\n#[total]\npub fn integrate(start: u32, readings: &[Reading]) -> u32 {\n"
  literal "    let mut total = start;\n    for sample in readings {\n"
  literal "        let amount = weighted("
  let x ← field
  literal ", "
  let y ← field
  literal ", "
  let z ← field
  literal ");\n        total = advance(total, amount);\n    }\n    total\n}\n"
  return ⟨p, x, y, z⟩
end Grammar

def Field.spelling : Field → String
  | .left => "sample.left"
  | .right => "sample.right"
  | .ticks => "sample.ticks"

def App.render (a : App) : String :=
  a.functions.render ++
  "\npub struct Reading {\n    pub left: u32,\n    pub right: u32,\n    pub ticks: u32,\n}\n" ++
  "\n#[total]\npub fn integrate(start: u32, readings: &[Reading]) -> u32 {\n" ++
  "    let mut total = start;\n    for sample in readings {\n" ++
  "        let amount = weighted(" ++ a.x.spelling ++ ", " ++ a.y.spelling ++ ", " ++
  a.z.spelling ++ ");\n        total = advance(total, amount);\n    }\n    total\n}\n"

def parseApp (s : String) : Option App := do
  let (a, []) ← Grammar.app.run s.toList | none
  return a

def integrator : App := ⟨sensor, .left, .right, .ticks⟩

theorem checked_source : parseApp source = some integrator := by rfl

theorem checked_bytes : source.toUTF8 = integrator.render.toUTF8 := by rfl

def App.iteration (a : App) (t : Word) (s : Reading) : Word :=
  let amount := a.functions.weighted (Field.read s a.x) (Field.read s a.y) (Field.read s a.z)
  a.functions.advance t amount

/-- The Rattle result is a left fold. Firmware also prints each nonempty prefix result. -/
def App.result (a : App) (t : Word) (ss : List Reading) : Word :=
  ss.foldl a.iteration t

def App.trace (a : App) (t : Word) (ss : List Reading) : Writes :=
  ((ss.scanl a.iteration t).drop 1).flatMap fun v =>
    (uartLine v).map (fun w => (0x60000000, w))

theorem simulation (t : Word) (ss : List Reading) :
    (integrator.result t ss, integrator.trace t ss) = Rattle.run sensor t ss := by
  induction ss generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have eq : integrator.iteration t x = Rattle.step sensor t x := rfl
    simp only [Rattle.run, ← ih]
    cases xs <;> simp [App.result, App.trace, List.scanl_cons, eq]

#print axioms checked_source
#print axioms simulation

theorem refines (t : Word) (ss : List Reading) :
    (integrator.result t ss, integrator.trace t ss) = specification t ss :=
  (simulation t ss).trans (Rattle.run_eq t ss)

/-- A validated loop entry, parameterized by the live register file and stable
    buffer. This intentionally does not treat the fixed boot array as writable. -/
def loopFromElf (file : List Nat) (m : Memory) (count : Nat) (r : Registers) :
    Option (Word × Writes) := do
  let (entry, image) ← loadElf file
  guard (entry = linkedOrigin)
  guard (loadedRegions image)
  executeLoop m count r

theorem live (m : Memory) (ss : List Reading) (r : Registers)
    (ne : ss ≠ []) (ok : uartConstants r) (data : layout m (r 9) (r 26) ss) :
    loopFromElf firmwareBytes m ss.length r =
      some (integrator.result (r 8) ss, integrator.trace (r 8) ss) := by
  rw [refines, loopFromElf, elf_loaded]
  simp [guard, source_loop m ss r ne ok data]
  rw [ite_eq_left loaded_regions]
  rfl

def initial : Word := BitVec.ofNat 32 0xfffffffa

theorem boot (r : Registers) :
    runElf firmwareBytes r =
      some (integrator.result initial fixture, integrator.trace initial fixture ++ endWrites,
        pcAt 0x160) := by
  have h := refines initial fixture
  rw [elf_boot, show specification (BitVec.ofNat 32 0xfffffffa) fixture =
        (integrator.result initial fixture, integrator.trace initial fixture) from h.symm]

/-- Each nonempty prefix is an independent invocation of the source slice
    function. Its last sum appears as the last full line for that prefix. -/
theorem prefix_line (t : Word) (xs : List Reading) (x : Reading) :
    integrator.trace t (xs ++ [x]) = integrator.trace t xs ++
      (uartLine (integrator.result t (xs ++ [x]))).map (fun w => (0x60000000, w)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons y ys ih =>
    have unfoldOne (v : Word) (s : Reading) (ss : List Reading) :
        integrator.trace v (s :: ss) =
        (uartLine (integrator.iteration v s)).map (fun w => (0x60000000, w)) ++
          integrator.trace (integrator.iteration v s) ss := by
      cases ss <;> simp [App.trace, List.scanl_cons]
    rw [List.cons_append, unfoldOne, ih, unfoldOne, List.append_assoc]
    rfl

def meets (a : App) : Prop :=
  (∀ ρ out, a.functions.weightFn.accepts ρ out ↔ out = a.functions.weightFn.body.eval ρ) ∧
  (∀ ρ out, a.functions.advanceFn.accepts ρ out ↔ out = a.functions.advanceFn.body.eval ρ)

def correct (a : App) (file : List Nat) : Prop :=
  source.toUTF8 = a.render.toUTF8 ∧
  meets a ∧
  (∀ t xs x, a.trace t (xs ++ [x]) = a.trace t xs ++
    (uartLine (a.result t (xs ++ [x]))).map (fun w => (0x60000000, w))) ∧
  (∀ t ss, (a.result t ss, a.trace t ss) = specification t ss) ∧
  (∀ (t : Word) (ss : List Reading),
    (a.result t ss).toNat = t.toNat + (ss.map contribution).sum ↔
    t.toNat + (ss.map contribution).sum < 2^32) ∧
  (∀ (m : Memory) (ss : List Reading) (r : Registers),
    ss ≠ [] → uartConstants r → layout m (r 9) (r 26) ss →
    loopFromElf file m ss.length r = some (a.result (r 8) ss, a.trace (r 8) ss)) ∧
  (∀ r, runElf file r =
    some (a.result initial fixture, a.trace initial fixture ++ endWrites, pcAt 0x160))

/-- No assumptions that parsing, loading, execution or the contracts succeed. -/
theorem source_to_firmware :
    ∃ a, parseApp source = some a ∧ correct a firmwareBytes := by
  refine ⟨integrator, checked_source, checked_bytes, ⟨contract_iff _ checked.1, contract_iff _ checked.2⟩,
          prefix_line, refines, ?_, live, boot⟩
  intro t ss
  have h := exact_input t ss
  rw [← refines] at h
  exact h

#print axioms checked_bytes
#print axioms prefix_line
#print axioms refines
#print axioms live
#print axioms boot
#print axioms source_to_firmware
end Weighted.Loop.Application

open Lean Weighted.Loop Weighted.Loop.Application in
run_cmd do
  let env ← getEnv
  for (n, d) in [
    (``source_to_firmware, ``checked_bytes), (``source_to_firmware, ``prefix_line),
    (``source_to_firmware, ``checked_source), (``source_to_firmware, ``Rattle.contract_iff),
    (``source_to_firmware, ``refines), (``source_to_firmware, ``exact_input),
    (``source_to_firmware, ``live), (``source_to_firmware, ``boot),
    (``live, ``elf_loaded), (``live, ``source_loop), (``live, ``refines),
    (``boot, ``elf_boot), (``boot, ``refines),
    (``refines, ``simulation), (``refines, ``Rattle.run_eq)] do
    let some decl := env.find? n | throwError "missing {n}"
    let some body := decl.value? true | throwError "missing proof {n}"
    unless body.getUsedConstants.contains d do
      throwError "missing dependency {n} -> {d}"
  logInfo "Verified Rattle to ELF proof dependencies"
