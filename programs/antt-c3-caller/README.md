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

The optional source replay checks a fresh, explicit AnTT proof of the exact source clause for the extracted arithmetic with **both AnTT kernels**, exports its resolved proof term, and translates it with two named lemma interpretations (`native.Nat.le_refl` and `native.Nat.sub-le` to the corresponding proven Lean lemmas). Lean checks the emitted term, the BitVec-to-Nat arithmetic correspondence, and the final caller theorem **using the translated term directly**. The term differs from a newly guessed Lean proof: the emitted Boolean elimination applies both mapped lemmas, and the replay rejects a missing or fallback proof body. The selected index satisfies the translated original proposition, not a substituted stronger one.

The source term used here is a **newly checked isolated proof of the original contract**, not a compiler-exported whole-crate Rattle MIR proof object. The two lemma interpretations are specific to this experiment; this is not a general soundness proof for the translator. The [existing scalar contract study](../../docs/Rattle2Rust-Contracts.md) separately checks the elaborated header. Neither procedure establishes full-application translation equivalence. The C3 emulator loads the ELF directly and no physical board is involved. Peripheral behavior beyond the UART observations, interrupts, compiler correctness, and whole-crate elaboration are outside scope.

## Reproduce

Use Linux, Python 3, `rustc 1.97.0 (2d8144b78 2026-07-07)` with target `riscv32imc-unknown-none-elf`, Lean 4.37.1 and its bundled `ld.lld`, and [Espressif QEMU 9.0.0](https://github.com/espressif/qemu/releases/tag/esp-develop-9.0.0-20240606) with the C3 machine and its runtime dependencies.

```sh
RATTLE_DIR=/path/to/pinned/rattle RUSTC=/path/to/rustc \
LEAN=/path/to/lean LLD=/path/to/ld.lld QEMU=/path/to/qemu-system-riscv32 \
bash programs/antt-c3-caller/reproduce.sh
```

The script builds in a fresh temporary folder, retains the ELF and mutated control, audits theorem dependencies, and compares the emulator's UART output against the eight expected rows. Use `RUST_SYSROOT` only when using a separately unpacked system library. It never opens a physical serial port and never writes an image to flash.

### Recheck the source proof and use it in Lean

Build `antt`, `antt-core`, and `antt-export` at the pinned Rattle revision before running the same command with `ANTT2LEAN_DIR=/path/to/pinned/antt2lean`. Pin public antt2lean to `a8226ccf33b75f8d422d927c6a7514460afdd1bd` in a clean checkout. For a low-memory build use the documented [Rust compiler wrapper](../../scripts/rustc-antt.sh) with the upstream AnTT toolchain. Our local replay also passed with Rust 1.97.0 (`RUSTC_BOOTSTRAP=1`, `-Zno-parallel-backend` on `antt-elab`, `-j1`, no LTO). The source replay retains `OriginalBound.antt`, `Exported.lean`, `Join.lean`, `join.audit`, and `antt-replay.json` in the fresh output folder. No whole-crate source proof object is claimed.
