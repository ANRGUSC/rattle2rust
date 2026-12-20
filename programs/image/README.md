# Executing the frozen 100 through a Rattle RV32 interpreter

[Protocol](PROTOCOL.md) · [Per-sketch ledger](../LEDGER.md) · [Direct application proofs](../finite/README.md) · [Native C3 baseline](../README.md#native-c3-baseline)

**What passed.** All 100 unedited sketches compiled to RV32IM objects in the documented virtual environment. Their translated instruction tables ran through one shared Rattle interpreter. All 300 observed cases matched the C++ execution. The 100 standalone C3 images booted in Espressif QEMU, including one empty upstream template. No board was flashed.

**What remains.** This route starts at the compiler output. A successful translation says nothing by itself about the accuracy of a particular SDK model or the equivalence of a separately written port. See the [updated application counts](../README.md) and the [separate per-sketch compiler](../aot/). Unrestricted L4 equivalence remains open for all 100.

## Results and denominators

| Set | Cases matched | Sketch text reached in profiles 0 and 1 | Sketch text reached across all three |
|---|---:|---:|---:|
| [Development](dev.json) | 240/240 | 13,686 / 31,355 | 15,033 / 31,355 |
| [Evaluation after repairs](held.json) | 60/60 | 3,396 / 6,778 | 3,848 / 6,778 |
| Total | 300/300 | 17,082 / 38,133 | 18,881 / 38,133 (49.5%) |

We count a text word once per sketch by PC in the linked sketch region, excluding harness and device code. All three profiles have the same sketch address layout. The 194,135 dynamic steps include harness and device instructions. Only seven sketches reached all text words. The upstream ExampleTemplate at index 9 consists of two returns. None of the percentages estimates coverage of arbitrary ESP32 programs.

The [frozen manifest](../frozen.json) has 100 distinct Git blobs and 38 families. The graph experiment had already exposed the 20 evaluation programs. The [first compiled attempt](https://github.com/ANRGUSC/rattle2rust/commit/476d551d27db3a7749a20b9c6a08147172c70581) accepted 17/20. ExternalWakeUp needed GPIO 33 and RTC declarations, SmoothBlink_ULP_Code needed ULP headers, and TouchWakeUp needed touch sleep declarations. All three were repaired after evaluation. The ULP example initially reached an assertion because its register offsets used incompatible chip bases. The corrected virtual register bank reaches deep sleep. No ULP coprocessor instructions execute here. The third profile uses knowledge of both partitions.

## Execution and proof boundaries

1. [collect.py](collect.py) checks Git blob identities before compiling with Espressif GCC and the Arduino headers. It selects 83 C3, ten C6 and seven P4 header profiles. Some need auxiliary declarations or feature flags such as classic Bluetooth, touch, camera and speech support. These settings model a virtual device. They do not make those peripherals available on a C3. The compiler timestamp is pinned to reproduce the original build banner embedded by sketch 93.
2. [link.py](link.py) links each object with an ABI harness. It runs constructors, setup and two loop calls if control returns. Code starts at 0x10000. Writable memory spans 0x20000 through 0x7ffff. The assembly [runtime](runtime.S) implements four memory/string functions. Imported SDK behavior is modeled with return values, small data structures, buffers and synchronous UART callbacks. Many library calls, including unsupported arithmetic helpers, return zero. The resulting ELF is an application under a test environment. It is not linked to the complete Arduino runtime.
3. [translate.py](translate.py) lowers contiguous executable words from GNU disassembly to actions for [Step.rt](Step.rt). The pinned AnTT grammar parses this shared interpreter. Rust builds the compatible subset for RV32IM and RV32IMC. [check.py](check.py) single-steps the C++ ELF with QEMU and compares all 32 registers and the PC after every step, then every byte of 384 KiB of writable memory. The first instruction replaces the initial Linux stack pointer. The replay harness takes only the step count, program and initial state as inputs.
4. [Image.lean](Image.lean) checks the translation against a binary decoder and proves that raw fetching and translated fetching agree at every PC, including indirect destinations and failures. The continuation theorem applies to every state and finite step count. It shares the instruction primitives on the two sides. [Observed.lean](Observed.lean) checks the actual observations, binding text words to initial memory and comparing the complete snapshots. [Evidence for profiles 0 and 1](all-observed.json) and [profile 2](ready-observed.json) gives digests of the regenerated proof inputs. The concrete certificates use native_decide and trust Lean's native compiler.
5. [symbolic.py](symbolic.py) separately interprets the lifted Rattle syntax and checks 42 operation forms against bit-vector formulas in Z3. It assumes valid encodings, x0 equal to zero, flat memory and sequential fences. Invalid memory accesses set the PC to zero. Nonzero unsigned quotient and remainder are arbitrary shared functions. The open-image extractor checks opcode side conditions for all the responsive images. [Ten step mutations](mutants.py) must admit counterexamples. The SMT argument trusts the extractor, solver and symbolic semantics. It is separate from the Lean theorem.
6. [Open.lean](Open.lean) runs only the sketch region, dispatching imports by PC to an arbitrary stateful host. Tasks have private registers and share memory. An adaptive scheduler can switch on each tick. For every finite sequence of inputs, switching between direct decoding and lowered execution preserves observations and the final result, including errors. The [100 instances](open.json) include 762 function symbols, some aliased, and 2,245 sketch imports before adding the five runtime labels. The theorem assumes atomic services and instruction interleavings. It does not model multicore weak memory, prove liveness or establish SDK correctness.

## Which paths actually finished

The two initial response profiles vary readiness and return values. Of 200 executions, 141 returned, 27 stopped at nonreturning imports, and 32 hit a call budget. Those 32 count only as prefix comparisons. The usual limit is 128 import entries. UART examples and the follow-up RMT completion profile use 1,024 where needed.

The [responsive environment](ready.py) additionally models queue creation, device commissioning, endpoint binding, network readiness, peer closure and RMT completion. Some structure offsets are specific to the pinned C6 headers. All [100 executions](ready.json) reached the expected boundary without hitting the limit. There were 93 returns, five sleep requests (16 and 97–100), one restart request (46) and an intentional diagnostics abort (33). Only the special scheduling experiment runs the FreeRTOS tasks concurrently.

[Queue.lean](Queue.lean) starts the compiled setup, checks the two task creation requests, runs each actual task entry with a separate stack and copies 65-byte messages through shared memory. [33 schedules](interleaved.json) combine eleven UART lengths from 0 to 257 with quanta of 1, 17 and 127. All 42,930 ticks and 14,033 switches together produced the expected payloads, printed prefixes, and unread lengths from the host C++ fixture. [Fifo.lean](Fifo.lean) proves capacity and conservation for any successful history in which all queue updates pass through that service. Sent messages equal the received prefix followed by the pending FIFO. It does not prove the physical FreeRTOS implementation.

## C3 firmware

[The standalone runner](board/standalone.py) builds a separate ESP-IDF image for each responsive sketch. The embedded payload contains the action table, import addresses and initial memory. The program runs until its linked end PC with a 100,000-step failure limit. No expected frames, terminal count or expected output are embedded. The host checks UART output against the C++ reference after execution, including every import PC and eight argument registers, all final registers and PC, the exact sparse final RAM and the step count. The [100 results](board/standalone.json) contain 3,816 call entries. Only the empty template made none. The app partitions contain 223,104–263,120 bytes. These are emulator programs using virtual services.

The separate [two-profile](board/results.json) and [responsive](board/ready.json) banked self-tests carry losslessly encoded reference frames. They check intermediate registers on the emulated C3. Both use a 128 KiB sparse arena and Rust indexing in place of the ordinary flat slice. Both reject a changed stack-pointer immediate. Their UART build identifiers cover the payload and runner sources. The [capture reader](board/monitor.py) rejects incomplete, wrong-build, repeated-boot and fault transcripts. Matching a log does not establish where it came from. Neither runner exercises physical peripherals.

## Reproduction

Use the project setup on Linux x86-64, GNU g++ with UBSan, Python 3.11+, Lean 4.19.0 including its Clang 15.0.1, Rust 1.90.0, qemu-riscv32 10.0.13 and the following pinned inputs. Keep Python assertions enabled.

| Input | Pin |
|---|---|
| [Arduino-ESP32](https://github.com/espressif/arduino-esp32/tree/ac961f671abd5ae1da0a15fd4bee71ed807c2cf3) | 3.2.1, ac961f671abd5ae1da0a15fd4bee71ed807c2cf3 |
| [Arduino IDF libraries](https://github.com/espressif/esp32-arduino-lib-builder/releases/download/idf-release_v5.4/esp32-arduino-libs-idf-release_v5.4-858a988d-v1.zip) | SHA256 4fc6eace642735036404c722d5602a379fe16378c72ffd060096cbef1c62d69d |
| [Espressif GCC 14.2.0](https://github.com/espressif/crosstool-NG/releases/download/esp-14.2.0_20241119/riscv32-esp-elf-14.2.0_20241119-x86_64-linux-gnu.tar.gz) | SHA256 a16942465d33c7f0334c16e83bc6feb62e06eeb79cf19099293480bb8d48c0cd |
| [Espressif QEMU 9](https://github.com/espressif/qemu/releases/download/esp-develop-9.0.0-20240606/qemu-riscv32-softmmu-esp_develop_9.0.0_20240606-x86_64-linux-gnu.tar.xz) | SHA256 47120e826cfec7180db8cb611a7a4aed2e9b2191c2a739194f8ce085e63cdd8d |

Put riscv32-esp-elf/bin and the Espressif QEMU bin directory on PATH. Set ARDUINO_CORE and IDF_LIBS to absolute paths to the Arduino source tree and extracted esp32-arduino-libs directory. From the repository root run the following commands.

~~~sh
bash scripts/setup.sh --with-rattle
source .venv/bin/activate
python -m pip install -r programs/requirements.txt pyelftools==0.33 z3-solver==5.5.0.0 esptool==4.9.0
bash programs/finite/check.sh
bash programs/image/study.sh
python programs/image/board/standalone.py --jobs 3
diff -u programs/image/board/standalone.json build/standalone/results.json
python programs/image/board/check.py
python programs/image/board/check.py --ready
python programs/image/board/monitor.py build/c3bank/uart.log
python programs/image/board/monitor.py --ready build/c3bank-ready/uart.log
python programs/ledger.py | diff -u programs/LEDGER.md -
python -m unittest discover -s tests -p test_image_study.py
~~~

The first script rechecks the direct ports' finite models, boot proofs and paired machine checks. The earlier [direct replay commands](../README.md#reproduction) produce the original eleven event logs. Run the two proof scripts sequentially because they share build/imgproof. Standalone images and captures land in build/standalone/001 through 100. Supply indices to build a subset. Firmware binaries are local artifacts. The scripts generate local flash files for emulation only. A physical trial requires a separate board, a reviewed memory layout, and an actual UART capture. The repository unit tests validate the evidence index. Recomputing the full experiment requires the commands above.
