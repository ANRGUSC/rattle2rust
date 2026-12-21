# A verified two-channel sample integrator

Each reading gives the current draw of two channels and the number of ticks for which both readings hold. A monitor needs the sum of the two channel integrals. [Two Rattle functions](../antt-sensor/src/lib.rt) add the channels **before** multiplying to save one multiply per reading. Does this transformation still work if the intermediate addition overflows?

Yes, for the **32-bit modular integral**. Lean checks that the result for any finite input stream equals

```text
(initial + sum(left_i * ticks_i + right_i * ticks_i)) mod 2^32
```

where the right side uses unbounded arithmetic. This also tells us exactly when the returned word is the unwrapped integral. It is necessary and sufficient that the unbounded total stay below 2³². Splitting the stream at any buffer boundary preserves the result, including when the first buffer wraps.

## How long can an ADC monitor accumulate safely?

For initial word `I`, per-channel maximum `P` and maximum ticks per reading `T`, [Window.lean](Window.lean) proves that every permitted batch of at most `n` readings is exact precisely when

```text
n × 2 × P × T ≤ 2^32 − 1 − I.
```

When either bound is zero, every batch is safe. Otherwise the maximum guaranteed batch size is the integer quotient of the right side by `2 × P × T`. One more reading fails for a concrete stream in which both channels and all durations are maximal.

| Two 12-bit channels, initial word zero | Guaranteed readings | First full-scale overflow |
| --- | ---: | ---: |
| Up to 1 tick per reading | 524,416 | 524,417 |
| Up to 1,000 ticks per reading | 524 | 525 |

[LoopWindow.lean](LoopWindow.lean) transfers this guarantee to the compiled loop head for any nonempty, stable buffer satisfying its layout and register conditions. It also proves successful termination with an incorrect unwrapped total for a full-scale batch one beyond the limit, whenever such a buffer is realizable. The example firmware itself supplies twelve readings.

## Reproduce

Use Python 3.11+ with the repository's `z3-solver==4.15.4.0` dependency. The [caller bootstrap](../antt-c3-caller/bootstrap-linux.sh) supplies the upstream pins and Linux tool versions. After building the upstream AnTT tools, set `RATTLE_DIR` and `ANTT2LEAN_DIR` to those two checkouts. Point `QEMU` at Espressif QEMU 9.0.0 for RISC-V, `RUSTC` at rustc 1.97.0 with the `riscv32imc-unknown-none-elf` standard library, and `LEAN` and `LLD` at Lean 4.37.1 and its bundled `ld.lld`. Use absolute paths. Run from the root of Rattle2Rust.

```sh
python3 -B programs/antt-c3-example/check.py
```

The command prints a new working directory, writes `report.json` after the source, leaf, stream, window and emulator checks, then writes `loop.json` after the compiled loop and entry-to-wait proofs. A complete run requires exit code zero and both files. The directory retains the generated Rust, four ELF images (two placements, each with a one-bit control), UART output, CPU traces, Lean files, and axiom audits.

## Two checks of the same arithmetic

The only new AnTT input is an import. Both upstream kernels check it against [the pinned standard library](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/lib/src/Nat.antt). The two checks use the same export and disable replacement proofs. Each requires the selected AnTT dependencies to be free of assumptions. Lean must report no axioms for every translated declaration, including the natural-number eliminator and its two computation rules.

1. `NamedPaths.lean` checks the original natural-number type, three arithmetic definitions and nine original proof terms. The translator must classify each law as `proof_term`. Only five named equality/path interpretations and a proposition-valued path motive are permitted.
2. `Source.lean` supplies the arithmetic used by the machine and stream proofs. This check includes all five original path definitions and both distributivity unfoldings, bringing the total to **20 translated declarations**. With the path definitions present, the translator classifies the nine laws as definitions. Lean independently checks that their types are propositions and that the proof bodies use the imported path definitions.

The [second check](original_paths.py) accounts for every item in the 22-item dependency closure of `std.Nat.add-mul`. Two sealing symbols (`std.Nat.@{mul-add}` and `std.Nat.@{add-mul}`) have no ordinary definition. Their source metadata and links to the sealed laws are checked. They remain unsupported and introduce no Lean declarations. Fourteen other items use one of six explicit core interpretations for equality and path operations. Consequently AnTT2Lean’s strict `--original-closure` gate fails on 16 items. The report keeps the complete list under `strict_closure_failures`, the individual rows under `full_path_replay`, and the first check under `original_terms` and `named_path_audit`.

## Source contract

The [sensor proof](../antt-sensor/) checks that each Rattle postcondition
characterizes exactly the corresponding bit-vector result. Both builds use
the clause-bearing source. The [older kernel](kernel.rt) is a reference for
the typed bodies. The importer refuses a different domain or altered body.
The arithmetic path still pins the original translator. A second checker
validates both opened sealing equations without changing the strict count.

## What the firmware checks cover

- **Translation.** The stock Rattle2Rust parser and Rust emitter process both functions. A separate two-operation renderer turns that same parsed tree into Lean bit-vector expressions. The Rust object links to a small, separately compiled [firmware harness](firmware.rs).
- **Machine execution.** The [checker](firmware.py) reads both complete function symbols from the ELF's executable load segment. [Machine.lean](Machine.lean) decodes the 12 bytes as five RV32IMC instructions across two leaf functions. It computes results, the return PC and register preservation for arbitrary initial registers. No data-memory semantics are needed in those functions.
- **Composition.** [Stream.lean](Stream.lean) checks the machine computation against the parsed expressions. It verifies both directions of the conversion between the generated type and Lean naturals, proves the recursive operations agree with natural arithmetic, then transports the exported distributivity and associativity proofs to prove the stream result. A Lean check inspects the elaborated proof bodies for the required references.
- **Linked loop and output.** The [loop certificate](LOOP.md) covers 300 of the 358 bytes of `firmware_main`, from offset `0x1a` through the branch to offset `0x146`, plus both leaf functions. [UART.lean](UART.lean) re-encodes both sides of the digit branches, checks the instruction bytes, and proves the thirteen stores per line spell `SUM ` followed by the eight lowercase hex digits and a newline. Lean connects the twelve actual ELF readings to the 156 modeled stores matching the emulator’s totals and the final total of 6,141,934.
- **ELF entry through the first wait instruction.** [Boot.lean](Boot.lean) checks the entry sequence, the stack frame and the final `END` line. The twelve stack stores preserve the reading buffer. The complete modeled path issues 160 UART stores before reaching WFI at `0x40380172` or `0x403821a0`. [Loaded.lean](Loaded.lean) checks every code and data region against a single loaded segment. The same proofs run on two separately linked images with different entry, main, leaf and sample addresses. The byte checks cover 12 entry bytes, 356 bytes of `firmware_main` including WFI, and 12 leaf bytes.
- **Control.** A one-bit change from `C.ADD` to `C.MV` drops the left channel. Lean exhibits a reading for which the contribution changes from 12 to 8. Espressif QEMU runs the original and changed images at both placements. Each run checks 12 UART totals and 24 actual function calls, including argument values, return PCs, returned results, and preservation of all other registers. The mutated trace must match the predicted single-channel calculation and differ from the original.

## Instruction-by-instruction emulator check

Espressif QEMU runs one instruction per translation block. A separate
[RV32IMC decoder](step_trace.py) uses the linked bytes and QEMU’s register
dump before each instruction to predict the next PC and all 32 integer
registers. It checks all predictions up to the first WFI, including both
call and return paths. A negative control changes one bit of register
`x17` in the last dump, leaving every output byte intact. The checker
must reject that last transition.

| Image | Transitions | Sample loads | Stack stores | UART stores |
| --- | ---: | ---: | ---: | ---: |
| Two channels | 815 | 36 | 12 | 160 |
| Left channel dropped | 822 | 36 | 12 | 160 |

The decoder infers store addresses and values from the instructions and
the observed pre-states. It compares them with the expected stack frame
and the independently checked UART output. QEMU does not report physical
memory transactions here. Each placement yields the counts above. The results
appear in `report.json` under `steps` and `mutation_steps` for both
`firmware` and `firmware.relocated`.

## Assumptions and scope

The stream theorem models an ABI caller supplying each reading and feeding the output back as the next total. The separate loop proof covers the linked buffer and UART store values under the stated memory and register assumptions. The entry theorem assumes successful loading of the ELF, writable stack memory and no interrupts. It stops at WFI. Boot ROM behavior, waking from sleep and the physical effect of peripheral writes remain outside the model. The parser, the two-operation renderer, the ELF reader, the instruction model and the interpretation of AnTT in Lean are trusted boundaries. These checks use standard-library arithmetic proofs and a newly written Rattle program. They do not establish whole-crate Rattle verification, hardware behavior, physical sensor accuracy or a general compiler-correctness theorem.
