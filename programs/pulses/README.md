# C++ to Rattle for ESP32 RMT

[Three source translations](results.json) agree with the unedited C++ on 168 events and 23,190 calls. Each program runs in four host configurations. Each configuration starts a fresh process, calls setup, then calls loop 13 times. Initialization and write outcomes vary. Completion waits include zero to three negative replies. All calls, arguments and responses and all 128 words of state were compared with the lifted program in Lean and the RV32IM and RV32IMC executions.

[lower.py](lower.py) recognizes these preprocessed declarations, calls, branches, loops and helper functions. It emits each pulse as two 16-bit values with the level in the high bit and the duration in the low 15 bits. The C++ [fixture](device.cpp) computes these independently using the actual array argument and count at the driver call. It observes the mode, wait parameter, pin, baud rate, RGB values, clock selection and serial messages. Text is normalized by collision-checked 32-bit tokens. The frequency test uses the fallback GPIO 21.

The [interaction proof](../io/) over the paired RV32IM binaries checks another 834 state pairs and 987 choices. Initialization, write and completion bits vary independently on every call. Busy waiting can continue indefinitely. The CPU test covers all six target CPU frequencies, two crystal frequencies and four bus frequencies. Its static index must match at every handler return.

## A discrepancy in the upstream example

Sketch 3 announces a second at each level. Its final blocking write requests the length of a 17-element array minus two, dropping the terminator and one low symbol. [Durations.lean](Durations.lean) executes both binaries through setup for every combination of modeled Boolean replies. Both submit eight high and seven low symbols. Each symbol has two halves of 25,000 ticks at 400 kHz. This means 1,000 ms high and 875 ms low at the requested clock. The symmetric 8/8 hypothesis fails. This describes submitted data, including on paths where a write fails. No physical pin was measured.

## Recheck

After [building the interaction checker](../io/), run `bash programs/pulses/check.sh`. The script verifies the frozen sources, generated Rattle, both replay targets, the paired executable certificates and the pulse counts.
