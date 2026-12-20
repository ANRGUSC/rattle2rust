# Stateful program verification

There are two sets of 100 ESP32 sketches. The original set has complete Rattle event handlers under simulated devices, with a restricted reference for Prefs2Struct. The second set has a fixed 80/20 partition. It now has 100 control graphs, 100 individually compiled RV32 translations, 100 [typed application translations](ssa/), 14 handwritten application ports, 13 generated from C++ and four [event-driven ports](events/) including the empty control. The evaluation set has already been exposed.

**[Results for each of the 100 sketches](LEDGER.md)** · [Application and machine-code proofs](finite/) · [C3 execution, assumptions and reproduction](image/)

## Where the second hundred stand

| Question | Evidence | Limits |
|---|---|---|
| Can we represent control flow? | 100/100 graph projections | Abstract guard choices and opaque actions |
| Can we translate application logic before RV32 instruction selection? | [100/100 via typed LLVM](ssa/), checked on RV32IM and RV32IMC. All 400 paired C3 emulator observations matched. | 399 complete modeled outcomes, one Bluetooth prefix. One sketch is empty. Shared virtual services. |
| What holds for unexecuted blocks? | Symbolic checks on 3,060 blocks. Lean checks successor and parallel assignments for 3,781 normal edges over arbitrary finite schedules. | The Lean theorem assumes equal block effects. Its concrete inputs come from the checker. |
| Do we have direct Rattle ports and C++ comparisons? | 31/100, 20,536 events and 306,455 calls | 26 development and five previously evaluated examples. One is the empty control. |
| How far do the application proofs go? | 20 finite tables, three optimized-IR boot proofs, one FIFO model. Three table cases also cover [all 32-bit replies](straight/). | Device interfaces and state projections are explicit assumptions. |
| Can we compare the compiled implementations for all modeled inputs? | 14 paired RV32IM checks, one detected instruction mutation per pair | Z3 and the executable loaders are trusted. The queue proof unit is a task iteration. |
| Can we prove agreement across arbitrarily long device interactions? | [17 paired RV32IM Lean checks](io/), including ten of the 14 symbolic pairs, [three RMT examples](pulses/) and [four event examples](events/) | Finite service alphabets, callbacks between handlers, fixed register convention |
| Does each compiled instruction agree with the translated machine code? | [100/100 for both IM and IMC](aot/), 57,672 PCs each, 200 rejected binary mutations | Checks one guest step for each modeled state in a user-mode ABI. Includes 19,539 harness and service PCs. |
| Can we execute translated firmware? | 100/100 separate C3 emulator images for each of the interpreter and ahead-of-time routes, 99 with external calls | Virtual services. The empty template stays in the denominator. |
| Has a physical board run this cohort? | 0/100 | Emulation only |

The [protocol](image/PROTOCOL.md) keeps the image study separate from direct application proofs. **The unrestricted L4 score remains 0/100.** Closing it requires a source model that accounts for all admitted inputs and effects, full state and callback correspondence, and justified environment contracts. A successful emulator run or graph theorem cannot fill a missing proof.

## Evidence by set

| Scope | Checked | Boundary |
|---|---|---|
| [Original 100](states.json) | 5,559 events and 60,553 calls. Lean and both RV32 binaries agreed on all 128 words after every event. | Original C++ supplies the call trace. Only the size-error path of Prefs2Struct is included. |
| [New 80 development](dev.json) | 354 function entries, 3,814 graph nodes, 7,628 outgoing choices | 68 opaque nodes, 10 files with parser errors |
| [New 20 evaluation](held.json) | 76 function entries, 794 nodes, 1,588 outgoing choices | 24 opaque nodes, 6 files with parser errors |
| [Four touch ports](touch/states.json) and [seven other ports](apps/states.json) | 16,930 events and 187,590 calls from original C++ under simulated devices | Development examples only. No inference of held-out application equivalence. |
| [Wakeup examples](wake/states.json) | 1,170 boots and 11,700 operations from unmodified C++ | EXT0, timer and default touch profiles under the retained-counter model |
| [Reset, fade, speech and template](events/) | 2,058 events and 16,826 calls | The empty control has six events and zero calls. Interrupt delivery is modeled. |
| [RMT](pulses/) | 168 events and 23,190 calls | The submitted pulse durations differ from the example’s console message. |
| [Storage](storage/) | 210 events, 67,149 calls. Ten C3 boots including remount checks. | Seven boot scenarios per program on host. Fresh LittleFS volume on emulated flash. |
| [FreeRTOS Queue](rtos/) | 2,050 paired trials and 11,438 messages. A 256-byte backlog can stall indefinitely. | Actual RTOS in C3 emulation with a modeled serial source. |
| [Ahead-of-time translations](aot/) | 38,133 static sketch PCs checked per target. 63,018 steps compared per target. | Responsive profile, external solver, virtual ABI. The separate C3 runs check 3,816 import calls. |
| [Compiled images](image/) | 300/300 trace agreements, 100/100 individual C3 emulator boots | 18,881 of 38,133 sketch text words reached. First evaluation attempt compiled 17/20. |
| [Earlier compositional checks](segments.json) | 22,973 distinct transitions across 211 artifacts | Adjacent states must match and each event must supply the checked device responses. |

**There is no 100% whole-program equivalence result.** The results below rely on the stated execution models. They do not certify the C++ parser, C++ memory model, Rattle elaboration, LLVM, complete processor semantics, device implementations or physical timing.

## What runs in Lean

[lift.py](lift.py) parses the common Rust/Rattle syntax of the hash-pinned ports, assigns scoped register numbers and inlines the five nonrecursive helpers. It uses the 32-bit target interpretation of usize. The supported fragment is determined by the port corpus. It relies on the accepted, well-typed source and the absence of aliasing across helper boundaries. It is not a Rust type checker.

[Exec.lean](Exec.lean) evaluates expressions with ordered effects, checked arithmetic, explicit wrapping, short circuiting, indexed memory, returns, helper scopes, loop exits and a recursion bound. Each device call must match its operation and both arguments before receiving the recorded response. Errors, extra calls and missing calls fail the comparison. [Compile.lean](Compile.lean) proves continuation lowering preserves this semantics for every command, state, response stream and fuel bound. The two semantics share primitives. A fuel error does not establish divergence.

[compare.py](compare.py) uses the pinned AnTT grammar, rustc and QEMU user mode on RV32IMC and RV32IM. It instruments the replay harness outside the port to emit the entire state after each event. Both binaries must agree byte for byte with Lean. [Trace.lean](Trace.lean) and [witness.py](witness.py) check the full original traces and snapshots again as Lean propositions. [Witness hashes](witnesses.json) bind the locally generated inputs. These checks establish agreement with observations of the binaries, not a proof of machine-code execution.

## From model to extracted program

Run `bash programs/bridge.sh` to regenerate the five syntax trees in [Button.lean](Button.lean), reject drift and check the following theorems. The Python extraction boundary remains trusted.

* [Bridge.lean](Bridge.lean) checks setup and both button handlers against the earlier model for arbitrary 32-bit counters. For every finite preempted history, the extracted commands consume the expected reports and finish with the same words as the driver model after completing an in-flight event. Pending queue entries remain pending. This uses the delivered history and the zero replies of the modeled output operations. The original sketch's split-poll counterexample still applies.
* [Restart.lean](Restart.lean) checks the order, data and count of calls in StartCounter, including wraparound. It composes successful restarts for any initial counter and any number of boots. The earlier power-cut model is separate.
* [Periodic.lean](Periodic.lean) checks setup and each of 460 reachable phases for LEDCSingleChannel, LEDCSoftwareFade and SigmaDelta against the earlier output models. Induction extends the result to any number of polls, assuming the modeled device replies. This checks duty writes, not physical waveforms.

## Concurrency

[Concurrent.lean](Concurrent.lean) permits arbitrary interrupt arrivals around take, finish and poll actions. One task owns program words. Each push or pop is atomic. The queue holds 32 waiting events and a handler may hold one more. A poll cannot overlap that handler. A prefix ending with a busy task is compared after flushing that one handler. Errors propagate. No assumption of a fair scheduler is needed for this safety result.

[Network.lean](Network.lean) composes any number of independently owned handlers. Each scheduling step may target any subset of owners, including a broadcast. Preserving each local action stream preserves the entire final state, including pending work and drops. Each compiled handler agrees after flushing with the serial interpreter on its local observations. This requires separate memories and queues, with device replies fixed in the events. It does not justify reordering effects on shared peripherals.

[Progress.lean](Progress.lean) proves the exact FIFO sequence. An accepted arrival has at most 31 queued predecessors and one in flight. If sufficiently many callbacks finish, its completion is at position 33 or earlier, counting from one. This bound counts completions, not elapsed time. It excludes rejected arrivals and gives no unconditional liveness guarantee.

[Segments.lean](Segments.lean) checks each event independently with its full recorded prestate, poststate, call arguments and return values. It proves that any finite schedule whose visible events form a path through these transitions reproduces the entire sequence of poststates. This allows new combinations and cycles. The external environment may rule out some combinations. Unseen device results, multi-consumer shared memory and interference inside device calls remain open.

The general compilation, serialization, progress, button and restart proofs use Lean kernel reasoning. Concrete witness, phase and graph closure checks use `native_decide`, adding Lean's native compiler and `Lean.ofReduceBool` to the trusted base. The proof commands print their axiom dependencies.

## Second benchmark

[freeze.py](freeze.py) selects 100 additional paths with unique Git blobs from the pinned Espressif release. It excludes all original paths and blobs. A seeded family partition reserves 20 examples from eight families. Round-robin selection balances the other 80 across 30 families. This is a single-repository study. The expansion is family-disjoint internally. Some libraries also occur in the original study. The [manifest](frozen.json) was committed before implementation and the control pipeline was frozen at 21058012 before evaluating the 20. The partitions are public within this repository.

[graph.py](graph.py) extracts function-local sequencing, branches, loops, break, continue and return. Each source span gets a program counter. The generated [development](control/dev/) and [evaluation](control/held/) programs encode both destinations and use device operation 801 for the statement effect or guard result. Event 0 initializes an entry PC. Event 1 advances a step. Zero means stopped. Regenerate graph.json for the map from PCs to source spans and entry points. A single empty template contributes zero nonterminal transitions. Both decisions are tested even for unconditional nodes.

[Closure.lean](Closure.lean) and [certify.py](certify.py) establish that, starting at any valid PC with other words zero, execution matches the extracted graph for every finite Boolean decision sequence. The check covers 9,216 nonterminal choices plus the halted state. It does not prove that the external decisions match C++ expressions. Calls, declarations and side effects are labels. Switches, preprocessing regions and unsupported statements may be opaque. A parse-error flag records syntax uncertainty. Functions are separate, with no automatic call graph or SDK linking.

The original [touch](touch/) and [other](apps/) application ports replace opaque decisions with program logic and device operations identified by numeric codes. Numeric identifiers represent fixed strings, SDK constants and device handles. Tests simulate all combinations of touch status bits and selected readings, UART and Bluetooth byte values, I²C availability, SPI transfers, USB button state, Thread roles, and Wi-Fi connection progress. These fixtures do not configure a radio or contact a service.

The Queue harness runs the original FreeRTOS task bodies one iteration at a time. The ten-entry FIFO is external state. A blocked receive yields. The driver checks message bytes, lengths, NUL termination and visible echo bytes. The port preserves the original uint8_t narrowing of available bytes. Inputs include 0, 1, 62, 63, 64, 65, 127, 255, 256 and 257 buffered bytes, saturation and embedded zeroes. Task creation succeeds in the fixture. No real scheduler, allocation failure, or concurrent modification of the FIFO during one task iteration is modeled.

## Native C3 baseline

[Native build results](native.json) cover the **unchanged upstream C++**, independently of the Rattle runs. Arduino-ESP32 3.2.1 built 65 images with the default DIO configuration. Five of those compile empty setup and loop functions. One is ExampleTemplate. The other four select USB fallback code with ARDUINO_USB_MODE=1. Nine more built with the 3 MiB huge_app partition. That gives 69 nonempty builds and 26 build failures. The larger partition changes the deployment layout. The study did not flash a board or test OTA availability.

| Result | Development | Evaluation |
|---|---:|---:|
| Nonempty with default partition | 44 | 16 |
| Additional nonempty with huge_app | 8 | 1 |
| Empty | 5 | 0 |
| Failed | 23 | 3 |

Failures include missing touch, Bluetooth Classic, Zigbee, OpenThread, SD_MMC and camera APIs or configuration. These are results for a particular SDK and board target. ESP32-family sketches can require a different chip. The modeled tests can still run for such programs. In particular ConsumerControl exercises its OTG code in the host fixture, while its C3 build selects empty fallback code. A successful build alone does not establish functional peripheral support.

## Reproduction

The [direct proof and image study instructions](image/README.md#reproduction) cover the new runs. The following commands reproduce the earlier graph, host and trace studies.

Use Linux, the project setup with pinned Rattle and AnTT, Python 3.11+, g++ with UBSan, Rust 1.90.0 with both RV32 targets, qemu-riscv32 and Lean 4.19.0. Set SDK to the Arduino-ESP32 3.2.1 core directory containing libraries/. Run without Python optimization so assertions remain active. The Lean interpreter needs a large stack for long device traces.

```sh
bash scripts/setup.sh --with-rattle
source .venv/bin/activate
python -m pip install -r programs/requirements.txt
SDK="$HOME/.arduino15/packages/esp32/hardware/esp32/3.2.1"
ulimit -s 524288
bash programs/bridge.sh
python programs/freeze.py "$SDK" | diff - programs/frozen.json
python programs/reference.py "$SDK"
python programs/compare.py
python programs/witness.py
for split in dev held; do
  python programs/expand.py "$SDK" "$split"
  python programs/certify.py "$split"
done
python programs/touch.py "$SDK"
python programs/apps.py "$SDK"
python programs/segments.py
python -m unittest discover -s tests -p test_programs.py
```

The generated proof inputs, logs and binaries stay under build/sem, build/control, build/touch and build/apps. The repository stores source, results and digests. To reproduce the C3 baseline with Arduino CLI 1.2.2 use a fresh build/expanded directory. Each invocation caches completed rows. Retry only rows reporting a partition size error.

```sh
for split in dev held; do
  python programs/native.py "$SDK" "$split"
  python programs/native.py "$SDK" "$split" --large
done
python programs/report.py
```
