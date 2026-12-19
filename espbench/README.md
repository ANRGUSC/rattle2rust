# ESP32 programs

Frozen before porting. The units are 100 Arduino ESP32 example sketches from [Espressif 3.2.1](https://github.com/espressif/arduino-esp32/tree/ac961f671abd5ae1da0a15fd4bee71ed807c2cf3/libraries). The enclosing example directory at the pinned revision supplies any supporting files. The selector uses tree metadata and favors small sketches after explicit family and path exclusions. It samples one repository and makes no claim that every example runs on every ESP32 chip.

Run `python espbench/freeze.py | diff - espbench/programs.json` to regenerate. A seeded subset search places whole library or peripheral families in the 20-program test set. The remaining 80 programs form the development set. Different families can still use the same underlying SDK. Keep failures in the denominator.

Use only development sources for implementation and tuning. Lock the translator, runtime, porting protocol and tests before opening the other 20 sources. Evaluate those once without shared changes. Track syntax, translation, complete program behavior under an explicit hardware model and hardware runs separately. A port of just one operation earns no full-program credit.

## Stateful program mode

```sh
bash scripts/setup.sh --with-rattle
source .venv/bin/activate
python espbench/fetch.py
./rattle2rust program espbench/ports/WireScan.rt --target rv32imc
python espbench/replay.py WireScan
python espbench/replay.py
python espbench/negative.py
```

Use Linux with g++, Clang 19 and qemu-riscv32. The fetcher verifies the Git blob hash of each development sketch. The replay command compiles and executes pinned example code locally with simulated device headers. An unqualified run regenerates [results.json](results.json) for every port. Missing sketches remain in the denominator. The negative test deliberately alters a sampling delay.

The program backend requires the upstream Rattle grammar, then uses the syntax common to Rattle and safe Rust. It keeps function bodies intact, adds a no_std module and a type check on the event entry point, and builds a Rust library with overflow checks. This is a compatibility path with no semantic preservation proof. The Rattle grammar check alone does not establish Rattle type correctness. The [C ABI](board/README.md) supports linking into other firmware.

An instance has caller-owned state, a slice of 128 u32 words. Event 0 initializes a fresh instance, 1 runs one loop iteration, and higher numbers deliver sketch-specific callbacks. The device function takes an operation number and two words and returns one word. [device.hpp](device.hpp) defines the operations and simulated responses. Serial text and fixed SDK settings are represented by identifiers or supplied by the adapter. Credentials and connections are simulated. [schedule.hpp](schedule.hpp) chooses the input sequence, including callback dispatch.

The host records each event followed by its ordered device calls. The RV32 program receives event inputs and device results, and must issue matching calls and arguments. The harness rejects extra or missing calls, mismatches, panics and timeouts. The test compares finite traces. It makes no claim about real radio behavior, actual elapsed time, all device responses, preemption, memory use on a specific board, or all control paths. In particular, UDP examples assume Wi-Fi association succeeds. Ticker dispatch is scripted. Stack and ADC values come from the simulator.

### Coverage boundaries

* ESP-NOW uses synthetic peer IDs, channel 6 broadcast traffic and a channel 1 serial bridge. The receiver sees new peers, failed registration, unicast and broadcast delivery, and periodic enumeration. Its state has room for 126 peer IDs. The radio adapter checks the initialized message prefix and frame length, ignoring unused trailing storage. The serial bridge tests byte order, backpressure and failed writes. No radio packets are transmitted.
* The Ethernet and HTTP adapters supply scripted connection, polling and response outcomes. HTTPS uses a successful allocation and an abstract clock and certificate configuration. Neither TLS nor the network stack is tested. MAC display compares the six decoded bytes, abstracting text casing.
* Mutex and semaphore runs use cooperative host contexts with specific schedules. They provide no guarantees for arbitrary interleavings. BLE, TWAI and audio use simulated peripherals. In particular TWAI transmit compares the identifier and payload, without modeling physical bus arbitration.
* Negative controls cover a changed ADC sampling period, a dropped ESP-NOW receiver delay, a changed frame length and corruption of a forwarded byte. Each mutant must compile and then fail replay for the expected reason.
