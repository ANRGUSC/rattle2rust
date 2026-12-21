# Testing the sensor loop with runtime data

Use a trusted local machine build containing both ELF pairs. Set `QEMU` to
the same Espressif QEMU executable used for the firmware study. From the
repository root, run

```sh
python3 -B programs/antt-sensor/runtime_probe.py /path/to/weighted-run
```

The command runs QEMU locally with networking disabled. It leaves the
original build directory untouched. Its JSON output records the original
ELF identities and a digest of the reference-checked running totals.

## What the test checks

The boot theorem uses the twelve linked samples. The separate
`source_loop` theorem starts at the loop head with a nonempty stream, a
stable word map, a matching end pointer and UART constants. To exercise
that second interface, the probe copies the entire linked load segment
byte for byte at its original address into a temporary ELF. A second
segment supplies a register initializer and a separate aligned sample
buffer. The initializer jumps directly to `firmware_main + 0x5c`.
The first loop frame must match every requested register. No generated
instruction computes a total or prints output.

The cases include zero duration, overflow, two permutations with the same
final sum, and seeded 32-bit readings and starting words. Buffer addresses
and unrelated registers vary. For each placement the probe runs ten streams
twice, with identical initial states for the original and single-bit
lost-left images. Every pair must differ and each must match its own
unbounded Python calculation at every prefix. A final trial changes only
the end pointer for the longest original stream, dropping the last sample.

The existing RV32 trace decoder checks transitions from the loop head
through the first WFI. The probe moves its load window with the current
reading and separately checks the complete ordered load addresses,
UART addresses and values, trailer state and serial output. The seeded
run covers 21 trials per placement, including 3,048 UART stores and
15,032 transitions per placement.

This is a bounded differential test. The initializer bypasses firmware
startup, so these cases give no evidence that the deployed entry point
accepts dynamic sensor inputs. They exercise aligned ordinary RAM only.
The Lean word map also permits abstract addresses for which an actual
device may fault or expose side effects. The test does not cover empty
input, hardware UART delivery, or arbitrary compiler translations.
