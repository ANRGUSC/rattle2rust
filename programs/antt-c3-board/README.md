# ESP32-C3 integrator validation

**Physical run pending.** The automated checks use Espressif QEMU and a simulated
OpenOCD session. The lab procedure below has yet to be run on silicon.

The [integrator](../antt-c3-example/README.md) uses twelve embedded readings.
This harness selects its primary layout, identified by the complete ELF and
the one loadable segment. There is no board-specific rebuild or UART shim.

| Reference | Expected value |
| --- | --- |
| ELF SHA-256 | `19b6bf04076e476fa3c29f10849e5740ec0bd8f556fb9c1bdc024f1335e80757` |
| Loaded bytes SHA-256 | `451e6055c0278e3d4810e2c07918752f23b67e670d30eabd37bbba9949c97921` |
| Loaded range | 532 bytes starting at `0x40380000` |
| Stack saves | 12 words starting at `0x3fcbffd0` |
| Stop condition | 815 transitions to the first WFI at `0x40380172`, before executing it |
| Output | 160 bytes, ending in `SUM 005db7ee\nEND\n` |

## Reproduce without hardware

Use Linux with Python 3.11 or newer. Follow the [integrator build](../antt-c3-example/README.md#reproduce)
or unpack its CI artifacts. Set `run` to the absolute path of the **same**
`weighted-c3-*` directory containing `firmware.elf`, `firmware.trace`,
`firmware.uart`, `report.json` and `loop.json`. Run these commands from the
repository root.

```sh
python3 -B programs/antt-c3-board/evidence.py "$run"
python3 -B programs/antt-c3-board/selftest.py "$run"
# Set QEMU to the absolute path of the Espressif binary from bootstrap-linux.sh.
python3 -B programs/antt-c3-board/qemu_probe.py "$run" > qemu-probe.json
```

1. The offline check recomputes the modular integral directly from the
   little-endian samples in the segment. It compares the reports, UART,
   register trace and [RV32IMC decoder](../antt-c3-example/step_trace.py).
   It checks two reported axiom lists. Replaying the Lean proofs still
   requires the integrator build.
2. The self-test feeds the QEMU trace through a fake Tcl socket and a Linux
   pseudo-terminal. It exercises capture, replay, packet fragmentation,
   early aborts and corruptions of the ELF, reports, register states,
   UART, RAM, provenance and receipt. It emits no lab record.
3. The live emulator probe starts three new child processes using the
   [QEMU debugger](https://www.qemu.org/docs/master/system/gdb.html) over
   private pipes. It fills the stack with `0xcc` and seeds x1–x31 with
   zeroes, all ones or distinct words. At every instruction it checks the
   PC, 32 integer registers, all 48 stack bytes and UART prefix. It checks
   all loaded bytes at entry and exit. The output explicitly says QEMU only.

## Supervised lab procedure

Use only a dedicated ESP32-C3 lab board whose current RAM and execution
state may be discarded. This procedure **overwrites SRAM and changes CPU
state**. It leaves the board halted on success. Use a separate local debug
session with no other clients, breakpoints or watchpoints. Preserve a log
of the board identity, wiring, tool versions, source revision and outcome.

1. Use the [Espressif JTAG setup](https://docs.espressif.com/projects/esp-idf/en/stable/esp32c3/api-guides/jtag-debugging/tips-and-quirks.html).
   Connect an independent RX-only USB UART adapter to UART0 TX and ground
   with compatible logic levels. Leave TX, DTR, RTS and adapter power
   disconnected. The harness needs a quiet UART0 already configured for
   115200 8N1.
2. Place the board in ROM download mode. Start Espressif OpenOCD locally
   with flash support disabled and halt in ROM. For a compatible built-in
   JTAG setup, an example starting point is

   ```sh
   openocd -c 'bindto 127.0.0.1' -c 'set ESP_FLASH_SIZE 0' \
     -f board/esp32c3-builtin.cfg -c 'init' -c 'halt'
   ```

   Verify that the single target is `esp32c3`, the PC is in ROM, machine
   interrupts are disabled and the firmware and stack ranges are available.
   ROM PC alone cannot establish download mode. OpenOCD target scripts may
   adjust watchdog state on halt. The runner uses the
   [Tcl endpoint](https://openocd.org/doc/html/Tcl-Scripting-API.html)
   at `127.0.0.1:6666`. It requires [register and memory commands](https://openocd.org/doc/html/General-Commands.html)
   and RISC-V ABI names including `fp` for x8.
3. After verifying those conditions and the offline baseline, select a
   unique inventory label, the independent UART device and a new file.

   ```sh
   python3 -B programs/antt-c3-board/capture.py "$run" \
     --board bench-c3-01 --serial /dev/ttyUSB1 --out bench01.json \
     --confirm-ram-step
   ```

   Capture reads the installed bytes back before staging PC. It checks each
   step against the decoder, then compares the wire bytes, saved stack frame
   and final image. It never requests a flash operation, reset or free run.
   On error, preserve diagnostics and check the board state locally before
   recovering. Power-cycle under operator control before reuse.
4. Keep the printed SHA-256 receipt separately in the lab log. Preserve
   the exact run directory and checkout. For replay set `receipt` from
   that independent log.

   ```sh
   python3 -B programs/antt-c3-board/evidence.py "$run" \
     --record bench01.json --sha256 "$receipt"
   ```

The capture contains the device path, board label and raw register values.
Review it before sharing. The receipt detects changes relative to the
operator's record. A fabricated trace could also satisfy these checks.
Every result therefore sets `hardware_attested` to false. Independent lab
provenance is required for a physical execution claim.

## Timing boundary

The firmware issues 160 UART stores without polling for capacity. The
[ESP32-C3 technical reference manual](https://documentation.espressif.com/esp32-c3_technical_reference_manual_en.pdf)
describes a default TX FIFO allocation of 128 bytes. Debugger pacing allows
bytes to drain between steps. A passing capture establishes agreement under
that pacing only. Free-running delivery, boot from flash, interrupts and
live sensor inputs remain separate experiments.

The [FIFO-aware experiment](paced/README.md) builds a separate image
and exercises saturation and delayed drains in QEMU. The lab harness
above accepts only the original ELF.
