# A verified two-channel sample integrator

Each reading gives the current draw of two channels and the number of ticks for which both readings hold. A monitor needs the sum of the two channel integrals. [Two Rattle functions](kernel.rt) add the channels **before** multiplying to save one multiply per reading. Does this transformation still work if the intermediate addition overflows?

Yes, for the **32-bit modular integral**. Lean checks that the result for any finite input stream equals

```text
(initial + sum(left_i * ticks_i + right_i * ticks_i)) mod 2^32
```

where the right side uses unbounded arithmetic. This also tells us exactly when the returned word is the unwrapped integral. It is necessary and sufficient that the unbounded total stay below 2³². Splitting the stream at any buffer boundary preserves the result, including when the first buffer wraps.

## Reproduce

Use Python 3.11+ with the repository's `z3-solver==4.15.4.0` dependency. The [caller bootstrap](../antt-c3-caller/bootstrap-linux.sh) supplies the upstream pins and Linux tool versions. After building the upstream AnTT tools, set `RATTLE_DIR` and `ANTT2LEAN_DIR` to those two checkouts. Point `QEMU` at Espressif QEMU 9.0.0 for RISC-V, `RUSTC` at rustc 1.97.0 with the `riscv32imc-unknown-none-elf` standard library, and `LEAN` and `LLD` at Lean 4.37.1 and its bundled `ld.lld`. Use absolute paths. Run from the root of Rattle2Rust.

```sh
python3 -B programs/antt-c3-example/check.py
```

The command prints the path of a new working directory and writes `report.json` only after all checks pass. The directory retains the generated Rust, two ELF images, UART output, CPU traces, Lean files, and axiom audits.

## What the checks cover

- **Source arithmetic.** The only new AnTT input is an import. Both upstream kernels check it against [the pinned standard library](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/lib/src/Nat.antt). AnTT2Lean replays three definitions, including the recursive add and multiply operations, and nine original proof terms with replacement proofs disabled. These twelve declarations must be axiom-free. The explicit interpretations are natural numbers and five ordinary equality/path operations.
- **Translation.** The stock Rattle2Rust parser and Rust emitter process both functions. A separate two-operation renderer turns that same parsed tree into Lean bit-vector expressions. The Rust object links to a small, separately compiled [firmware harness](firmware.rs).
- **Machine execution.** The [checker](firmware.py) reads both complete function symbols from the ELF's executable load segment. [Machine.lean](Machine.lean) decodes the 12 bytes as five RV32IMC instructions across two leaf functions. It computes results, the return PC and register preservation for arbitrary initial registers. No data-memory semantics are needed in those functions.
- **Composition.** [Stream.lean](Stream.lean) checks the machine computation against the parsed expressions. It proves the recursive operations agree with natural arithmetic, then transports the exported distributivity and associativity proofs to prove the stream result. A Lean check inspects the elaborated proof bodies for the required references.
- **Control.** A one-bit change from `C.ADD` to `C.MV` drops the left channel. Lean exhibits a reading for which the contribution changes from 12 to 8. Espressif QEMU runs both images. Each run checks 12 UART totals and 24 actual function calls, including argument values, return PCs, returned results, and preservation of all other registers. The mutated trace must match the predicted single-channel calculation and differ from the original.

The stream theorem models an ABI caller supplying each reading and feeding the output back as the next total. The compiled loop, boot path, memory layout and UART behavior receive emulator checks only. The parser, the two-operation renderer, the ELF reader, the instruction model and the interpretation of AnTT in Lean are trusted boundaries. These checks use standard-library arithmetic proofs and a newly written Rattle program. They do not establish whole-crate Rattle verification, hardware behavior, physical sensor accuracy or a general compiler-correctness theorem.
