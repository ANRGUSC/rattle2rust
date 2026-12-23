# Verified two-channel energy meter for ESP32-C3

The meter integrates two supplied power samples over an elapsed interval. The
unit is microjoules, because one milliwatt times one millisecond is one
microjoule. Each channel must supply 0 through 25,000 mW. Each interval must
be 1 through 1,000 ms. Invalid measurements leave the total unchanged.
Accumulation saturates at 2^64−1 microjoules. The total is monotonic, and its
value is exact for the supplied integer samples until that limit.

This is a sampled-energy estimate. Sensor accuracy, the time base, correct
association of power with its interval, and missed measurements remain
physical/input assumptions.

## Reproduce

On x86-64 Linux, install Rust 1.97.0 with the
`riscv32imc-unknown-none-elf` target, Lean 4.37.1, and Espressif's QEMU
`esp_develop_9.0.0_20240606` with its host libraries. Set the executable
paths RUSTC, LEAN, LLD (Lean's ld.lld), and QEMU. The
[CI workflow](../../.github/workflows/energy-meter.yml) pins these tools and
checks the emulator archive SHA-256.

From the root of this repository:

```sh
python3 -B programs/energy-meter/test_host.py
python3 -B programs/energy-meter/replay.py /tmp/meter-proof > meter.json
```

The output directory contains freshly compiled ELF files, Rattle and Lean
inputs, and UART evidence. The replay builds three variants:

| Image | Behavior |
| --- | --- |
| normal | Boot with ten fixed readings, cross 2³², exercise invalid bounds. |
| near | Relocated boot with four readings, reach 2⁶⁴−1 and stay there. |
| live | Continually accept measurement frames over UART0 and return the cumulative uJ value. |

The upstream Rattle workflow independently checks the total function and its
monotonic postcondition with the proof-bearing Bazel target. Its source digest
must match the Lean replay report. The narrow lowering rejects any unrecognized
source, so a changed Rattle program requires a new proof.

## Live demo

Run the live ELF in the pinned Espressif emulator:

```sh
"$QEMU" -M esp32c3 -nographic -nic none \
  -device loader,file=/tmp/meter-proof/live/firmware.elf,cpu-num=0
```

After READY, send one LF-terminated frame containing three lowercase
eight-character hexadecimal fields, with no separator: left mW, right mW,
elapsed ms. For example, `000000010000000200000005` contributes 15 uJ and
returns `ENERGY 000000000000000f`. Invalid numeric values leave the total
unchanged. Malformed frames produce ERR and are discarded through the next LF.
Each well-formed frame causes one call. There is no retry, deduplication or
persistent storage protocol. The total resets on reboot.

[serial_protocol.py](serial_protocol.py) is a host client for an actual serial
connection. It reads CSV measurements, waits for a fresh READY, sends one
frame at a time, and checks the returned total independently. The physical
INA226 option uses [ina226_host.py](ina226_host.py) on a Linux acquisition host
with two already configured I2C sensors. Supply the actual calibrated shunt
resistances and device addresses. It avoids calibration-dependent current and
power registers, instead converting the bus and shunt voltage measurements
using the [TI INA226 datasheet](https://www.ti.com/lit/ds/symlink/ina226.pdf).
The host sends each measured pair and elapsed milliseconds to the ESP32-C3
over a serial link. Its readings use the end-of-interval sample as the estimate
for that interval. The host rejects out-of-range measurements and stops on a
missing or inconsistent acknowledgment.

The bare-metal UART application uses the
[ESP32-C3 UART register definitions](https://github.com/espressif/esp-idf/blob/v5.4.2/components/soc/esp32c3/register/soc/uart_reg.h)
and assumes UART0 has been configured and the static ELF segment loaded at
its linked address. QEMU supplies that environment. Physical boot, clock and
UART pin configuration, actual sensor wiring and acquisition have not been
verified or tested. A flashable bootloader-integrated image is separate work.

## Evidence boundary

- [Meter.lean](Meter.lean) checks the exact recognized UTF-8 source. It proves
  bounds, no overflow of the accepted u32 contribution, monotonicity,
  saturation, and the exact sum for arbitrary finite streams.
- [Machine.lean](Machine.lean) checks the 60-byte arithmetic leaf with a
  restricted individual-instruction RV32IMC semantics, integer register ABI,
  explicit branches and return. Execution is deterministic and the theorem
  covers arbitrary scratch-register values.
- [Elf.lean](Elf.lean) reads the actual ELF bytes into Lean, checks the
  relevant program header and load map, selects the compiled leaf, and proves
  the result for every u64 total and every three u32 arguments. It composes
  arbitrary sequences of invocations of that installed leaf. The caller must
  supply arguments according to the RV32 ABI. The model abstracts the return
  to a caller marker.
- [Boot.lean](Boot.lean) replays each fixture from an initial PC with zero
  integer registers through arrival at the first WFI. Each instruction, all
  integer registers and memory access logs, and the entire ordered UART output
  are checked against the loaded bytes and the source-defined prefix energies.
  This is an independent restricted ISA model with immutable IRAM and
  a write-only stack. It excludes interrupts, faults and physical UART delivery.
- [live_test.py](live_test.py) tests the real live firmware against a separate
  integer reference on varied well-formed and malformed frames. The live
  arithmetic leaf has the same universal machine-code theorem.
- [LivePath.lean](LivePath.lean) independently checks a complete concrete
  interactive trace from entry with two valid input frames and a malformed
  one. The execution consumes exactly those FIFO bytes, models the recorded
  status responses, reads only initialized stack words, and produces READY,
  the correct prefix energies, and ERR in order. All CPU transitions are
  checked by the kernel. The poll count may vary across runs. Universal live
  input parsing, perpetual execution, timing and physical delivery remain
  outside the proof.
- [negative.py](negative.py) rejects a changed channel limit, changed
  postcondition and changed loaded opcode. The audit rejects native or
  additional axioms.

The source interpretation, the admitted ISA instruction semantics and the
hardware/ABI model are trusted definitions. The proof accepts only these
specific binaries and their matched source. It does not assume Rust compiler
correctness. It does not certify general Rattle translation, all RV32IMC
instructions, physical metrology, or all hardware behavior.

## Campaign 5: arbitrary finite protocol streams

The additional [Protocol.lean](Protocol.lean) models a bounded receive
buffer and LF-delimited framing. The pure decoder interprets three
eight-character lowercase hexadecimal words. The kernel gate
checks proof obligations for all finite byte lists: bounded buffer size,
no reply for a partial frame, equivalence to a complete payload decoder,
one reply and reset per frame, composition across arbitrary byte chunks,
monotonic accumulation, and the exact saturated sum of complete readings.

[ProtocolLeaf.lean](ProtocolLeaf.lean) replaces each modeled arithmetic
call with an execution of the installed ELF's independently checked leaf.
The parser and UART control flow remain abstract; the separate concrete
LivePath certificate and emulator tests do not prove that every decoder
instruction path refines this model. No liveness claim is made under
arbitrary peripheral schedules.

After the existing replay, check the new proof gate and QEMU stress suite:

```sh
python3 -B programs/energy-meter/protocol_certify.py /tmp/meter-proof/live
```

The separate [protocol_stress.py](protocol_stress.py) suite passed locally and in CI against the linked live ELF in pinned ESP32-C3 QEMU: 645
frames, final total 5,645,646,354 uJ, deterministic response digest
`e138204aba5be8406d18f8ae5b0ea9e129e9a5a9976d12f76d075c92d1a72589`.
It tests every split point of a valid frame, arbitrary seeded inputs,
malformed positions, truncated inputs, overlength frames, numeric bounds,
multiple frames in a write and post-error recovery. This avoids UART
overrun by pacing long payloads; it is not a proof of fault-free delivery.
All 15 named theorem audits passed on the merged Campaign 5 code. See the [main-branch CI run](https://github.com/ANRGUSC/rattle2rust/actions/runs/51309499303) for the proof and QEMU artifacts. The machine-level guarantee covers the installed arithmetic function; the parser and UART transitions are modeled.
