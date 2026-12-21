# AnTT contract to ESP32-C3 caller pilot

This check follows an original Rattle compiler obligation across a real call edge. At Rattle commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`, `was_loaded_alone` guards its call to `is_pair(w.out, lower_row(row, is_high))` with address equality and `row < INSTS`. The original `lower_row` contract is `result ≤ row`, not strict inequality. `INSTS` comes from the upstream optimizing instruction limit, 2²¹.

The reproducer checks the upstream revision, the exact source-file SHA, the original contract text, the call expression, and the capacity constant. It then compiles the exact `lower_row` body into its own Rust object and links it to a Rust port of the caller's guard. The port takes the address-comparison result as a Boolean and returns the row chosen for `is_pair`, or `0xffffffff` if it would not call. It **does not** implement `is_pair`, table lookup, the rest of `was_loaded_alone`, or the complete Rattle compiler. The guarded call is a slice of the real compiler, not a claim about a complete application.

## What is machine-checked

| Check | Result |
|---|---|
| Lean decoded the scoped 34 executable bytes | 13 RV32/RVC instructions, guard through tail-call and callee return |
| Exact execution | Every 32-bit row, either valid ABI flag and arbitrary other registers; no memory accesses in the slice |
| Caller safety | A selected row is no larger than its input and below 2²¹ |
| Standalone C3 emulation | 8 expected UART observations across zero, decrement, max valid index, guard bypass and excessive index |
| Negative controls | A kernel-checked witness distinguishes strict from non-strict inequality; changing the guard shift from 21 to 20 changes its output and the exact-byte check rejects the modified ELF |

The matched ELF SHA-256 is `ff1c4096fd099849b733a44fc0224b9663ae516cb3b90d2e0ebcb078d8fa36fe`. The scoped executable window SHA-256 is `a74949bc605a63418fda4886c5fa3cebdbd896c0f1ab5f3243958e57105a22a2`. The script checks the exact code window against the checked literal in Lean and records the full ELF digest. The certificate is not a proof about the UART harness or every byte of the ELF. In the small interpreter a return terminates the modeled call with the value in a0; the relative-PC model represents the verified tail-call target inside the adjacent symbols. Out-of-scope opcodes are rejected. The Lean audit admits only `propext`, `Classical.choice`, and `Quot.sound`.

The [source replay](SOURCE.md) uses the original recursive AnTT proof
of `std.Nat.sub-le`, checked by both upstream kernels. It translates
all 17 declarations in the proof's dependency closure and the isolated
Rattle relation with no library mappings, replacement proofs or Lean
axioms. Lean checks the connection to machine arithmetic and inspects
the actual proof references. A negative control replaces the imported
argument with a valid independent Lean proof. The type still checks,
but the proof reference audit rejects it.

The [linked caller proofs](EDGES.md) check 144 distinct bytes (53
instructions) of the larger image. They establish how both callers
transfer the computed index to `is_pair`. The earlier capacity check
uses two explicit call summaries for arbitrary inputs.
[Words.lean](Words.lean) proves normal return, register preservation
and a bound on the result of every `words_below` invocation with a
row below 2²¹ and an observed function length at most 16.
[FirstCall.lean](FirstCall.lean) follows the linked guard through that
call and the second JALR. [Lookup.lean](Lookup.lean) proves the first
bucket decision for tables with 1–64 buckets. For stale tables, empty
tables and tables whose heads all fall at or below the applicable cutoff,
the caller proof establishes both returns and rejection under explicit
input and stack separation conditions. Lean also executes both calls from the linked bytes on all 20 guarded traversals
in the shape fixtures. It checks the 40 returns, callee-saved registers
and subsequent branches. Two malformed input examples instead reach
Rust panic entries.
The [scalar contract study](../../docs/Rattle2Rust-Contracts.md)
separately checks elaborated headers. These proofs leave the full
optimizer, whole-crate Rattle elaboration and physical execution open.

## Reproduce

Use Linux, Python 3, `rustc 1.97.0 (2d8144b78 2026-07-07)` with target `riscv32imc-unknown-none-elf`, Lean 4.37.1 and its bundled `ld.lld`, and [Espressif QEMU 9.0.0](https://github.com/espressif/qemu/releases/tag/esp-develop-9.0.0-20240606) with the C3 machine and its runtime dependencies.

```sh
RATTLE_DIR=/path/to/pinned/rattle RUSTC=/path/to/rustc \
LEAN=/path/to/lean LLD=/path/to/ld.lld QEMU=/path/to/qemu-system-riscv32 \
bash programs/antt-c3-caller/reproduce.sh
```

The script builds in a fresh temporary folder, retains the ELF and mutated control, audits theorem dependencies, and compares the emulator's UART output against the eight expected rows. Use `RUST_SYSROOT` only when using a separately unpacked system library. It never opens a physical serial port and never writes an image to flash.

### Recheck the source proof and use it in Lean

Build `antt`, `antt-core`, and `antt-export` at the pinned Rattle revision before running the same command with `ANTT2LEAN_DIR=/path/to/pinned/antt2lean`. Pin public antt2lean to `76cfea5638109289ebdcaa2f68c9a9a379dcc4dd` in a clean checkout. For a low-memory build use the documented [Rust compiler wrapper](../../scripts/rustc-antt.sh) with the upstream AnTT toolchain. Our local replay also passed with Rust 1.97.0 (`RUSTC_BOOTSTRAP=1`, `-Zno-parallel-backend` on `antt-elab`, `-j1`, no LTO). The source replay retains `OriginalBound.antt`, `Exported.lean`, `Join.lean`, `join.audit`, and `antt-replay.json` in the fresh output folder. No whole-crate source proof object is claimed.

## Expanded optimizer case: real `is_parted` and table lookup

The broader firmware runs the original source bodies for `is_parted`, `was_loaded_alone`, `is_pair`, its copied-word scan, address comparisons and the load-only value-table lookup, including bucket chains, version restrictions, exact key equality and dominator checks. It builds input Mid using the original `copy_after_key` fixture from Rattle's `simplify/tests/shapes` suite. The generator reads the pinned Git objects, records their hashes, erases only Rattle contract annotations for the compiled bodies, and verifies the source test-case parameters. The runtime substitutes small arrays for the optimizer's multi-million-row allocations and records an explicit projection of the prefix state: one retained load, its writer and version, and two small dominator intervals. This is not a capture from a running full optimizer.

| Case | Expected local decision mask (bit 0: re-load low, bit 1: re-load high) |
|---|---|
| Packed copy, no lane instructions | 0 |
| Packed copy, previously loaded low word | 1 |
| Packed copy, previously loaded high word | 2 |
| Destination gap of 16 bytes, or low word read before/after its stores | 0 each |
| Source displacement zero | 1 in the isolated rule |
| Missing writer, stale version, non-dominating entry, or mismatched defining address | 0 each |

The from-zero case is a deliberate projection boundary. The original full simplify fixture reports **no final vector pair** there; the local rule returns a reload decision under the explicit prefix used here. Neither observation implies the other. No full optimizer output is asserted.

The runner checks all **11 UART masks** and reads the emulator's real program-counter/register trace. It sees **12 direct calls and returns** at the exact linked `lower_row` symbol, six each from `was_loaded_alone` and `is_parted`. For the high-word fixture these are `(0, true) → 0` and `(3, true) → 2`. The larger ELF's ten callee bytes are identical to the literal verified by `execute_lower` for **all** 32-bit rows, both Boolean arguments, and arbitrary other registers. The source replay's `exported_lower_bound` directly uses the emitted checked AnTT term to certify that modular return. The two caller windows and their assumptions are described in [EDGES.md](EDGES.md). The complete caller bodies receive emulator tests. Flipping the helper's compressed conditional branch made the three accepted shape masks disappear in the actual emulator. `shape.json` records the byte, trace, input/output and mutant evidence.

The full upstream compiler targets x86-64, uses huge static tables for whole-program passes, and the official self-hosting sequence calls for 32 GiB on x86-64. This C3 pilot preserves just the original rule bodies and exercised load-table behaviors, and does not claim a full compiler port or a mechanically extracted whole-crate source proof. Both the broad and narrow checks use QEMU only.

### Pinned Linux bootstrap

With `git`, `curl`, `rustup`, `elan`, Python 3, a C toolchain and Espressif QEMU's host libraries installed (on Ubuntu 24.04 install `libslirp0 libsdl2-2.0-0 libgcrypt20`), run:

```sh
PILOT_DEPS=/path/to/scratch bash programs/antt-c3-caller/bootstrap-linux.sh
```

To run the [sample integrator](../antt-c3-example/) in the same environment,
install the repository's Python dependencies and set `C3_EXAMPLE=1`.

The wrapper pins both Git inputs, Rust and target libraries, Lean and the checksum-verified Espressif emulator, builds the AnTT checkers serially if necessary, and reproduces both firmware runs. Already installed matching toolchains may be supplied with the variables above. The wrapper's full replay was tested using installed pinned binaries; dependency acquisition used the same pins in the scratch experiments. The wrapper doesn't require sudo, change the default compiler, open board device files, or flash hardware.

### Lookup collisions and the bounded decision matrix

The same command builds two additional C3 images in a separate `matrix/`
directory. The first runs the extracted decision logic across a Cartesian
product. The second changes only the temporary lookup loop so that it stops
after the first bucket entry. Both images report every decision over UART.
The test compares each decision against an independent Python policy, checks
the sequence numbers, and requires the precise set of changes in the second
image. The original shape image used for byte proofs stays separate.

| Input | Values |
| --- | --- |
| Source displacement | −2147483632, 0, 32, 2147483615 |
| Earlier load offset | −8, 0, 8, 16 |
| Store gap | 0, 8, 16 |
| Extra read | Never, before stores, after stores |
| Six independent flags | Lanes enabled, missing writer, stale version, non-dominating block, address mismatch, bucket collision |

With this projected prefix, adjacent stores and no extra read allow reuse
when the lane and lookup guards pass. The earlier load must match the low
or high address. A newer 32-bit entry has the same hash as the matching
64-bit entry and must be skipped. This gives 9,200 zero decisions, eight
low and eight high. Stopping at the collision suppresses exactly eight
of the sixteen positive decisions. The checker records both ELF digests,
the decision digest and the changed indices in `matrix/original.json`.
These 9,216 cases exhaust the listed product only. The matrix is separate
from the stock simplify suite and the universal proofs.
