# Frozen case 3 · RMT end of transmission

The sketch converts driver replies to C++ booleans. Its Rattle translation
compares the raw words against zero. A driver returning 256 is a useful test.
The C++ condition succeeds, while an accidental low-byte test reports failure.

This lane covers arbitrary 32-bit replies **in the source models**. The
[existing binary study](../../io/README.md) instead returns Boolean or void
representatives. The optional linked check below tests those representatives
against the source protocol. The unrestricted L4 score stays unchanged.

## Reproduce

Use Linux, Python 3.11+, g++ with UBSan, host rustc and Lean. The source
lane was checked with rustc 1.97.0 and Lean 4.37.1. Set `RUSTC` and `LEAN`
to absolute executable paths to override the defaults. Use a fresh output
directory and the unchanged [upstream sketch](https://github.com/espressif/arduino-esp32/blob/ac961f671abd5ae1da0a15fd4bee71ed807c2cf3/libraries/ESP32/examples/RMT/RMT_EndOfTransmissionState/RMT_EndOfTransmissionState.ino)
or set `ARDUINO_CORE` to the checkout of that revision and omit `--source`.

```sh
python3 -B programs/pulses/eot/check.py --source "$SKETCH" --out build/eot
```

The runner checks the [manifest](../../frozen.json), Git blob, C++ device
adapter and Rattle digests. It preprocesses the original C++, reruns
[lower.py](../lower.py) and compares the result with the committed port.
It writes `eot.json` only after all requested checks pass.

## What is proved

- [EOT.lean](EOT.lean) prints the exact preprocessed C++ and Rattle files
  from structured representations. The C++ side computes string tags,
  packing, call arguments and error paths. Taking the original array size
  minus two yields eight high and seven low symbols. The Rattle side uses
  its own literal calls. Lean checks equality of both plans.
- [Wide.lean](Wide.lean) proves agreement at every prefix, including both
  conditional diagnostics, the ignored initial write result and arbitrarily
  many empty polls. A service can change state, depend on the full previous
  history, return any 32-bit word or block. The history theorem compares
  every request, raw reply, handler memory and final service state. A fresh
  setup starts with 128 zero words. The sketch has no registered callbacks
  or mutations to the global pulse data.
- [Controls.lean](Controls.lean) checks that the longest setup path needs
  34 observations through return. One less fails. Other controls drop one
  high symbol, change an error message or break repeated polling. These
  source proofs use kernel reduction, with no native decision oracle.

The runner also compiles the actual sketch with [device.cpp](../device.cpp)
and the Rust-compatible Rattle file as separate host programs. It compares
216 traces covering the Cartesian product of six words at each of three
driver replies. The programs agree on 6,768 calls and check state after
polling. Masking the initialization reply down to a byte changes exactly
72 traces. The finite host experiment is separate from the universal theorem.

## Optional RV32 check

First build the [interaction modules](../../io/README.md) and
[paired RMT images](../README.md#recheck). Supply the frozen lifted image
with the tools used to build the interaction modules.

```sh
python3 -B programs/pulses/eot/check.py --source "$SKETCH" --out build/eot-linked \
  --binary build/pulses/RMT_EndOfTransmissionState/binary.json
```

[Binary.lean](Binary.lean) checks each path of each RV32 binary against
the source plan and requires a stable post-setup polling state. This
additional computation uses `native_decide`. The runner pins the lifted
digest from [results.json](../results.json). The generic soundness proof
lifts a successful certificate to arbitrary prefixes. It maps Boolean
responses to zero or one and ignored responses to zero before resuming
the CPU. A null `linked_digest` records that this concrete check was skipped.

The adapter, preprocessing and meanings of this C++ and Rattle fragment
remain assumptions. Empty polls model one scheduler choice. The study
does not justify SDK internals, service memory writes outside the modeled
world, mid-handler interrupts, arbitrary raw CPU return registers, compiler
correctness or physical timing. No board result follows.
