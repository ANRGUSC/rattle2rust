# Compiling each RV32 application to Rattle

The [frozen cohort](../frozen.json) has 100 sketches. This route starts from the C++ compiler's RV32IM output for each sketch in the [responsive virtual environment](../image/). It produces 100 different Rattle sources and validates their linked Rust functions, including code that no test input reached.

| Partition | Sketch words | All guest PCs | RV32IM | RV32IMC | C3 boots | C++ steps replayed per target |
|---|---:|---:|---:|---:|---:|---:|
| [Development](dev.json) | 31,355 | 47,026 | [80](dev-machine.json) | [80](dev-compressed.json) | [80](dev-c3.json) | 54,025 |
| [Previously exposed evaluation](held.json) | 6,778 | 10,646 | [20](held-machine.json) | [20](held-compressed.json) | [20](held-c3.json) | 8,993 |
| Total | 38,133 | 57,672 | 100 | 100 | 100 | 63,018 |

The additional 19,539 PCs belong to startup and virtual services. The original template at index 9 has empty handlers. All 99 other images made external calls. All 20 evaluation programs passed this follow-up on the first run with their existing repaired fixtures. They were already exposed in earlier studies.

## Exact scope

1. [emit.py](emit.py) generates a balanced tree of tests on the PC. Each leaf calls a named Rattle operation with four literal operands. AnTT checks the entry function, each group of up to 192 leaves and [the operations](Ops.rt) as separate compilation fragments. The Rust backend joins those fragments. The runtime receives no opcode table. ROM bytes remain visible for data loads. The code still represents guest registers, PC and memory.
2. [Dispatch.lean](Dispatch.lean) builds an independent tree and prints it back to text. [verify.py](verify.py) checks byte equality against every emitted source including helpers, validates every linked row against the [binary decoder](../image/Image.lean), and checks the tree's denotation at every legal address. The all-PC theorem includes invalid addresses as failed lookups. A tree reduced to its first operation was rejected in all 100 cases.
3. Lean proves history equality for arbitrary finite sequences, task choices, shared memory, state-dependent scheduling, and a common host that handles imports atomically. The proof assumes identical meanings on admitted calls. [prove.py](prove.py) separately checks all 42 lifted operation forms against bit-vector ISA equations for every modeled state and operand. It detects 42 changed link or fall-through PCs. The solver results are external to Lean.
4. [machine.py](machine.py) reads executable bytes in the linked **user-mode** ELF and symbolically runs the Rust function for each valid guest PC. It compares every resulting word against the decoded C++ instruction using an arbitrary word index, checks state access bounds, saved registers and the return address. The input is a 131,105-word aligned state at 0x100000, x0 is zero, the guest PC is fixed for that query and the remaining words are symbolic. The native stack starts at 0x300000 with 4 KiB reserved. Unresolved control, invalid accesses, a feasible path past 512 steps, an unsupported encoding or an inconclusive solver result fail validation. The maximum explored returning path was 81 instructions for IM and 79 for IMC. Each target rejected all 100 binaries with their entry instruction replaced by a return.
5. The first machine pass timed out on division. Both ISA models now parameterize the unsigned nonzero quotient and remainder by the same arbitrary functions. This includes ordinary unsigned division. Zero-divisor results and signed magnitude, sign and overflow handling remain explicit. The [compressed decoder](compressed.py) keeps the original instruction lengths. The [independent disassembly check](audit.py) agreed on [121,889 occurrences of 2,275 distinct encodings](encodings.json) in the translated functions.
6. [run.py](run.py) compares all registers and the PC after every observed C++ step and every byte of final writable memory under QEMU on both targets. [c3.py](c3.py) builds ESP-IDF applications using a sparse memory adapter and checks 3,816 import calls, final state and steps over UART. These images run without the oracle. The different sparse implementation, firmware link and flash execution have differential tests only.

## What the result leaves open

The solver trusts the executable loader, decoder, virtual ISA and Z3. Lean's concrete input checks use native_decide. Grammar acceptance is separate from a proof about the full Rattle elaborator. The ISA model treats FENCE.TSO as a no-op under sequentially consistent memory, defines invalid data accesses by PC zero and excludes self-modifying code. The host theorem permits external state transitions. It does not justify an arbitrary SDK implementation or C++ memory ordering.

The 100 binary checks apply at a compiled instruction boundary. The user-mode ABI, complete host firmware, actual device drivers, interrupt timing and all C++ source behaviors are distinct obligations. This is why the [source application score](../LEDGER.md) stays separate. No physical board observations were made.

## Rebuild

Follow the [pinned setup](../image/README.md#reproduction), including the image study. Run with both QEMU variants on PATH from the repository root.

```sh
bash programs/image/study.sh
bash programs/aot/study.sh
```

For index 1, inspect the generated WebServer source in build/aot/001/Program.rt. The same directory contains both ELF files, the emulator flash image and UART log. The evidence comparison ignores whole-ELF metadata differences across build paths and checks executable text digests. The solver checks its own complete input ELF before each run.
