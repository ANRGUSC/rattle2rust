# Campaign 8: genuine compiler MIR, normalized and tied to the exact ELF

Input is the MIR that the pinned upstream Rattle compiler itself emits, not the
project's own scalar parser. Two results are counted apart, never added:

- **Normalization.** Lean's kernel checks that the structured MIR program, with
  its calls, equals one call-free pair of total expressions (when it is
  defined, and its value) for every input. Faults are part of the statement.
- **Translation.** Lean's kernel checks, for every register input,
  `runElf image fuel r = runProgram program u32 (regArgs n r)`: the exact linked
  RV32IM ELF returns what the compiler's MIR returns. Both sides are `Option`,
  so a MIR fault would have to match; `defined` proves there is none.

| Development programs (80) | Kernel-checked |
|---|---:|
| Accepted by the MIR adapter | 79 |
| Normalization | 79 |
| Machine certificate of the ELF | 80 |
| Translation, MIR to ELF | 79 |

Measured at commit `5ef8393c02e2` with two workers in about nine minutes; rows, hashes
and axioms are in `evidence/development.json`.

The one program without MIR is `free`: the compiler rejects its declaration
(`app_free`: the literal in `32.wrapping_add(read)` is inferred as `i32`).
It stays in the denominator. The held-out 20 were run once with the frozen
code: 20 of 20 in both counts, see [the results page](../../docs/CAMPAIGN8.md)
for what that does and does not show. `slice` calls `app_depth`, which is itself a held-out program; its body is only inlined
as a helper, as the evaluation rules allow, and has no result of its own.

## Files

- `snapshots/`: the compiler's packed MIR for five unchanged modules and for
  buffers without `app_free` (the campaign 7 byte-preserving split), plus the
  bodies of upstream core's non-generic `u32`, `i32` and `bool` functions, where
  methods such as `min` and `wrapping_add` live. CI rebuilds them with a
  read-only token and compares every byte (`export.py check`).
- `adapter.py`: renders a function and all it calls as a Lean program. It
  rejects anything else by cause (`test_adapter.py`).
- `MirV2.lean`: the semantics. It follows upstream's
  `logic/semantics/language/src/Operators.antt`: operators work on mathematical
  integers of any width and sign; strict overflow, a zero divisor and a strict
  shift out of range are faults, also in dead assignments. Direct calls, switch,
  casts, `bool` values, rotates and shifts of either amount type are covered.
  A function can only call those listed after it, so there is no recursion.
- `NormalizeV2.lean`: `normalize_correct`, for every program and input.
- `TranslateV2.lean`: `mir_to_elf`. `ProveV2.lean`: search tactics on top of
  `bv_kernel`; the kernel checks what they find.
- `coverage.py`: runs a split and audits the axioms of every theorem.

Not modelled, and rejected: loops, memory, aggregates, generic or indirect
calls, `abort`, floats. Signed strict arithmetic, signed division and negation
have semantics but are not normalized. No development program needs them.

## Trusted

Lean's kernel, the wire decoder (`rattlec`), `adapter.py`, the semantics above,
and the ELF selector and RV32IM model of campaigns 5 and 6. That the snapshot is
the compiler's output for the source is checked by CI, not proved. The Rust
text that is compiled to the ELF comes from this project's own translator, but
nothing about that translator is assumed: the theorem is about its output bytes.

## Rerun

```sh
export LEAN=/path/to/lean-4.37.1/bin/lean RUSTUP_TOOLCHAIN=1.90.0
export PYTHONPATH=/path/to/rattlec   # pinned at ef9a3c67d6da
python contracts/campaign8-mir/test_adapter.py
python contracts/campaign8-mir/coverage.py OUT --split development --workers 2 \
  --check contracts/campaign8-mir/evidence/development.json
```

The held-out split needs `--implementation COMMIT`, which checks that every
model, adapter and snapshot file is identical to that commit. A Lean run may
use 6 GB, and solver limits are wall-clock, so an overloaded machine can prove
fewer programs, never a wrong one.
