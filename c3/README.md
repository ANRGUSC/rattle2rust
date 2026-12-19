# ESP32-C3 firmware and stateful refinement

This follow-up uses 13 unchanged ports from the [frozen benchmark](../espbench/), four development and nine previously evaluated held-out sketches. Selection happened after evaluation. It adds no independent generalization score. The [driver](driver.cpp) links the RV32IMC Rust static library against Arduino-ESP32 and ESP-IDF. Each image includes one program. A 32-entry queue carries interrupt arguments and timestamps. Only the Arduino loop task calls Rust after setup. A poll follows at most 32 dequeues.

## What ran

[The recorded matrix](results.json) has 13 ordinary images and two test variants of FunctionalInterruptStruct. All 15 linked as 32-bit RISC-V firmware. The build checks the symbols for the app, dispatcher and device callback. Ten ordinary images met their listed QEMU checks. Five of those ten have only liveness evidence. No physical measurements were taken.

The 13 ordinary images were built from hash-checked ports while AnTT was compiling. After the bootstrap, the pinned Rattle parser accepted all 13. Rebuilding each static library through the grammar-checked path at the same location reproduced the exact bytes used for linking. Both fixtures were then built through the complete pipeline. The matrix records Rust, archive, application and merged flash hashes. Paths and build metadata may change hashes between machines.

| Image | Strongest observation in full-system QEMU |
|---|---|
| StartCounter | A fresh flash copy produced 1 through 5 across software restarts. |
| LEDCSingleChannel, LEDCSoftwareFade, SigmaDelta | Sampled duty state and direction matched the loop count. No waveform measurement. |
| ledcWrite_RGB | Repeated the three phases in order. |
| FunctionalInterruptStruct, FunctionalInterrupt, GPIOInterrupt | Repeated polls with no external edges. |
| RepeatTimer | Polls continued. Zero alarms were observed. The stop input can end the timer. |
| WireScan | Polls continued with 553 I²C errors. No successful sensor exchange was established. |
| AnalogRead | Watchdog during ADC conversion. |
| LEDCFade | SDK rejected the target duty. The driver aborted on failure. The original sketch ignored the error. |
| ledcFrequency | SDK aborted while reading the LEDC clock selection. |
| Additional timer fixture | Five initial interrupts and a 40-event burst produced 37 deliveries, eight drops and counts 19 and 18. The third poll produced no extra report. |
| Additional GPIO fixture | Built. Requires a wired board. |

[Native controls](controls.py) compiled the three failing original sketches from their pinned Git blobs, using the same SDK, target and emulator. All three reproduced the corresponding SDK symptom. Symbolizing the two panic traces with riscv32-esp-elf-addr2line placed both ADC runs in adc_oneshot_hal_convert and both frequency runs in ledc_ll_get_slow_clk_sel. This does not establish how a board behaves. QEMU uses a virtual instruction clock. Earlier wall-clock runs under build load also showed intermittent watchdog resets on FunctionalInterrupt and SigmaDelta. No timing guarantees follow from these runs.

## What Lean proves

* [Stateful](Stateful.lean) relates two button counters and pending flags to four program words. It proves a circular array implements the bounded FIFO, including wraparound and rejection when full.
* [History](History.lean) shows that the reports equal the serial sketch reports on the delivered event history. An arrival still waiting behind a poll remains invisible to that poll.
* [Preemption](Preemption.lean) permits arbitrary arrivals between the locked pop and the unlocked Rust dispatch. For every finite schedule, completing a pending handler in the model yields the same state and reports as a dequeue with immediate dispatch. One task owns program state. A second pop or poll must wait for dispatch.
* [Accounting](Accounting.lean) proves that arrivals plus initial outstanding work equal completed callbacks, rejected arrivals and outstanding work at the end. Outstanding work includes the item in flight. The device loss counter tracks rejections modulo 2³².
* [Outputs](Outputs.lean) proves equality of the duty sequences for arbitrary finite loop counts under the two fade invariants and for 8-bit sigma-delta wraparound.
* [Persistence](Persistence.lean) proves equality of reports and durable state for arbitrary sequences of resets before printing, between print and commit, and after commit. It assumes successful atomic storage writes. A printed value can repeat after an interrupted boot. The stored value advances once per commit modulo 2³².

**Why unrestricted equivalence fails.** Start with one pending press. Print 1, allow another press, then clear the flag. The counter is now 2 with no report pending. A serial poll followed by a press would leave a report pending. A press followed by a poll would print 2. Lean checks this distinction and the host harness injects the callback into the original sketch at that point. Preserving the serial specification is an explicit design choice.

These are handwritten transition models. The proof assumes atomic queue critical sections, serialized task access, and the stated device behavior. It does not connect arbitrary C++ or Rust source semantics to machine instructions, establish scheduler fairness or cover multiple consumers. The host comparisons check the original sketch bodies and compatible Rust syntax against concrete executions. The Lean reference also [generates](Stimulus.lean) the seven expected serial observations used in the interrupt test. AnTT checks syntax only.

## Reproduce from the repository root

Use the project Python environment with pyelftools, Rust 1.90.0 with riscv32imc-unknown-none-elf, Lean 4.19.0, g++ with UBSan, Arduino CLI 1.2.2 with esp32:esp32@3.2.1 and Espressif QEMU esp_develop_9.2.2_20260417 on PATH. The firmware build needs the pinned Rattle checkout and AnTT from the project setup. SDK below is the Arduino core directory containing libraries/. Omitting the path for check.py fetches the pinned files.

```sh
scripts/setup.sh --with-rattle
. .venv/bin/activate
SDK="$HOME/.arduino15/packages/esp32/hardware/esp32/3.2.1"
python -m unittest discover -s tests -p test_c3.py
python c3/check.py "$SDK"
python c3/build.py --timer
python c3/bench.py --qemu timer
python c3/build.py --loopback
python c3/build.py
python c3/controls.py "$SDK"
python c3/matrix.py
```

The matrix writes build/c3/matrix.json and per-image serial logs. It exits nonzero for failed rows. A timeout bounds each observation, so slow hosts can use the single-image bench with --seconds. Each run uses a disposable copy of the merged DIO flash. The host suite checks 65,536 eight-action schedules near counter wrap, one million seeded stress actions, 20,000 boots per counter implementation, and 102 + 102 + 256 reachable duty states followed by wraparound.

## Physical loopback

Use a dedicated ESP32-C3 with the four pins free and disconnected from other devices. With power off, connect GPIO6 to GPIO4 and GPIO7 to GPIO5. GPIO6 and GPIO7 are outputs only in the loopback build. Confirm the board pinout first. The following upload overwrites device firmware. Set PORT to the board's 115200-baud UART interface and reset when prompted.

```sh
arduino-cli upload -p "$PORT" -b esp32:esp32:esp32c3:FlashMode=dio --input-dir build/c3/loopback/images build/c3/loopback/firmware
python c3/bench.py --serial "$PORT"
```

The monitor requires the GPIO fixture marker, exact ordered reports, three samples and two increasing heartbeats. The timer fixture lacks the marker. A marker identifies the build and cannot authenticate a physical device. Save the UART trace with the board revision and image hash.

Review the pin map before trying ordinary images. Logical button pins 16 and 23 map to 4, 17 and 18 to 5, and timer stop 0 to 3. I²C uses 4 and 5, ADC uses 2, sigma-delta uses 5, and PWM uses the port's own pins. StartCounter writes the my-app counter in NVS and resets repeatedly. Device messages use numeric telemetry. No image was flashed during this campaign.
