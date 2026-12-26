# Rattle2Rust

Run a scalar subset of Rattle on **32-bit RISC-V**. Rattle2Rust translates functions into safe, allocation-free `no_std` Rust, links one executable per function and checks the resulting RV32IM or RV32IMC machine code with [RV2Lean](https://github.com/ANRGUSC/rv2lean). It also supports constrained model proposals, offline replay, a C caller and an experimental ESP32-C3 project.

[Anthropic's pinned compiler supports x86-64 Linux only](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#L25). Rattle2Rust supplies an experimental route to RV32. **All 14 upstream functions with explicit postcondition proofs now have corresponding AnTT and Lean checks** over a shared scalar contract language. Both AnTT kernels checked the native primitive laws and the scalar contracts in headers elaborated with Rattle’s clause builders. Lean proved the shared arithmetic laws determine the operations and verified the domains and result relations for 28 RV32 images. The header replay uses isolated declarations. Whole-crate resolution, MIR simulation and program effects remain open.

[Contract study and trust assumptions](docs/Rattle2Rust-Contracts.md) · [Contract evidence](evidence/contracts/) · [AnTT → Lean cross-check](docs/antt2lean.md)

[Research report](REPORT.md) · [Coverage and refusals](docs/coverage.md) · [Architecture and trust](docs/architecture.md) · [ESP32-C3](esp32c3/README.md) · [Proof index](evidence/index.json)

## Verified compiler output (Campaign 8)

For the 100 bounded scalar programs of the frozen [six-category study](diverse/README.md), Lean's kernel now proves three separate things for every input: the genuine compiler MIR normalizes (79 of 80 development, 20 of 20 held-out programs), the exact RV32IM ELF returns what that MIR returns (79 of 80, 20 of 20), and the ELF meets the program's written contract (80 of 80, 20 of 20). The held-out programs were run once after a freeze, and they are the project's own ports, not external code. [Results, causes and limits](docs/CAMPAIGN8.md) · [One annotated application certified from contract to ELF](frontends/campaign7-clamp/README.md)

## Reusable compositional verification (Campaign 5)

The [scalar-fragment verifier](contracts/campaign5/README.md) checks source recognition, typed Rust lowering, and complete linked RV32IM instruction sequences using reusable Lean theorems rather than a separate machine proof for each program. It admits arbitrarily long straight-line sequences of wrapping add/subtract/multiply and three bitwise operations over two `u32` arguments. A successful, fail-closed ELF validation proves the modeled source result for **every** pair of 32-bit inputs, with finite execution to the ABI continuation. Eight compiled fixtures passed the Lean gate and 457 independent QEMU comparisons.

The [AnTT2Lean cross-repository proof](https://github.com/ANRGUSC/antt2lean/tree/main/campaign5/contract-bridge) connects the original checked clause evaluator and its Lean interpretation to an actual linked `equal_sub` ELF: for all equal 32-bit arguments the modeled executable returns zero. The fixed Rattle header is recognized exactly; its equality predicates have an explicit atom interpretation. This does not establish arbitrary upstream header elaboration or Rattle MIR correctness.

[Proof replay and assumptions](contracts/campaign5/README.md) · [Compositional CI](https://github.com/ANRGUSC/rattle2rust/actions/workflows/campaign5-composition.yml) · [Cross-repository CI](https://github.com/ANRGUSC/antt2lean/actions/workflows/campaign5-contract-bridge.yml)

## Flagship demonstration: verified ESP32-C3 energy meter

[Run the energy meter](programs/energy-meter/README.md) to see Rattle source, original AnTT verification, Rust lowering, and Lean proofs tied to the actual linked RV32IMC ELF bytes.

The meter accumulates energy from two power readings in milliwatts and elapsed time in milliseconds. Its 64-bit microjoule total saturates instead of wrapping. Invalid readings leave it unchanged.

| Evidence | Result |
| --- | --- |
| Universal update and finite-stream proofs | Exact accepted-sample accumulation until saturation, monotonicity, and unchanged totals for invalid inputs |
| Linked RV32IMC arithmetic | Universal instruction-level proof for the installed function in all three firmware images |
| Complete fixed-input firmware boots | 1,166 and 559 checked instruction transitions through first WFI |
| Live UART firmware | 234 QEMU cases covering valid, out-of-range and malformed measurement frames |
| Arbitrary finite protocol streams | 15 kernel-audited obligations for bounded buffering, complete-frame decoding, saturation and composition with the installed arithmetic leaf; 645 additional QEMU exchanges |
| Concrete live interaction | A Lean-checked instruction trace from entry through receipt of two valid frames and a malformed frame, with correct ordered replies |

The [reproduction guide](programs/energy-meter/README.md), [recorded certificate results](programs/energy-meter/observed.json), and [CI workflow](.github/workflows/energy-meter.yml) document how to rebuild and check the evidence.

**Scope:** the arithmetic theorem covers all inputs under the modeled ABI and restricted ISA semantics. The full boot and live interaction proofs cover concrete executions. The arbitrary-input protocol theorem uses a modeled parser and UART transitions, composed with the instruction-checked leaf; it is not a universal machine-code proof of the decoder. Physical sensor accuracy, bootloader integration, interrupts and perpetual execution remain open. The project is a research prototype.

## Reproduce the C3 proofs

The [sample integrator](programs/antt-c3-example/) connects original
AnTT arithmetic proofs to two Rattle functions compiled to RV32IMC.
Lean proves the modular sum for every finite stream and the exact limit
before overflow. For two 12-bit channels with one tick per reading and a
zero initial total, the guaranteed limit is **524,416 readings**.
The [linked firmware proof](programs/antt-c3-example/LOOP.md) covers
the twelve-reading image from ELF entry to its first wait instruction,
including 160 ordered UART stores. This uses a small instruction model
with uninterrupted execution and successful memory accesses.

The [optimizer study](programs/antt-c3-caller/) connects an upstream
subtraction bound to machine instructions in two callers. A separate
9,216-case experiment checks bounded lookup behavior. Both studies run
original and deliberately changed programs in Espressif QEMU. Physical
board behavior and general compiler correctness remain open.

On Linux with the [bootstrap prerequisites](programs/antt-c3-caller/#pinned-linux-bootstrap)
and repository Python dependencies installed, run both studies with

```sh
C3_EXAMPLE=1 PILOT_DEPS="$PWD/.deps/c3" bash programs/antt-c3-caller/bootstrap-linux.sh
```

## Source comparisons, AnTT and ESP32 programs

[100 bounded embedded ports](diverse/) passed on both targets. [Source comparisons](diverse/upstream/) compile the pinned C-family and Rust bodies in adapters and check optimized LLVM return values against Rattle. All 100 pass under the documented domains and environment models. This leaves source-level undefined behavior, omitted effects and compiler correctness outside the proof.

[Both AnTT kernels](pilot/) checked 56 equivalences between elaborated Rattle contract clauses and translated Lean predicates across the original 14 functions on both targets. They also checked all 200 Lean machine-correspondence theorems for the diverse ports. These results use excluded middle. Z3 checks the functional results for those ports.

The [ESP32 program benchmark](espbench/) contains 100 manual Rattle ports from one Espressif release. [79 of 80 development sketches](espbench/results.json) and [20 of 20 held-out sketches](espbench/held/results.json) matched the original sketches’ simulated device traces in QEMU on both targets. The remaining [Preferences example](espbench/partial/) has separate error-path and repaired-reference checks. The [C interface](espbench/board/) exposes a program as a static firmware library. These stateful tests provide finite replay evidence. The scalar proofs above do not extend to complete sketches.

Our [ESP32-C3 firmware study](c3/) covers 13 of those ports using Arduino-ESP32 bindings. Ten ordinary images met their QEMU checks, including five with liveness evidence only. Lean proves model-level properties for five programs, including preemptible interrupt delivery and persistent restarts. Physical validation remains open.

[Executable Lean and 100 additional sketches](programs/) brings the ESP32 study to **200 programs**. On the original 100 traces, both RV32 targets agreed with Lean on all 128 words after every event. Five earlier models now connect directly to extracted commands.

A new [typed translation study](programs/ssa/) covers the frozen second set of 100 sketches. The translator starts from the C++ compiler's LLVM intermediate representation. Across 800 ESP32-C3 emulator boots, the generated Rattle/Rust and C++ versions matched on 399 complete modeled runs and one bounded Bluetooth retry trace. The checker compares the emitted code with all 3,060 LLVM blocks. Lean proves that all 3,781 normal edges preserve the destination and parallel assignments given the same block effects. The SDK is simulated. No physical execution or unrestricted source-equivalence claim follows.

For the [second hundred](programs/LEDGER.md), all 100 compiled C++ images now have [separate Rattle translations](programs/aot/) checked at every modeled instruction boundary against linked RV32IM and RV32IMC machine code. All 100 booted in C3 emulation with virtual services. One source is an empty template. Three profiles together reached 49.5% of sketch text. [31 direct ports including the empty control](programs/) have C++ comparisons, including [ten filesystem translations](programs/storage/) tested on emulated flash. Lean checks [arbitrary-length interactions](programs/io/) for 17 paired binaries, [including the submitted RMT pulses](programs/pulses/). It covers [arbitrary service replies](programs/straight/) on three sketches and a [FreeRTOS queue stall](programs/rtos/). Unrestricted source equivalence and physical execution remain open.

## Embedded study

[100 ESP32-C3 register readers](embedded/README.md) have exact contracts proved for both RV32IM and RV32IMC. These are distinct bit layouts in one algorithm family. They are scalar Rattle ports of externally documented fields, separate from the 18/96 upstream Rattle result. [Five streaming programs](embedded/apps/README.md) exercise framing, pulse filtering, brightness control, queue monitoring and a watchdog in QEMU. The [prebuilt binaries](embedded/applications.zip) run with qemu-riscv32 and use stdin and stdout.

## Try it

Use an x86-64 Linux development machine with Python 3.11 or newer, venv, Git, GCC, rustup and [elan](https://github.com/leanprover/elan) on PATH. You need network access during setup and space for a sibling RV2Lean checkout and the Rust and Lean toolchains. For the second emulator and C comparison install Clang 19 and qemu-user, including `qemu-riscv32`. Run commands from the root of the Git checkout.

```sh
scripts/setup.sh && scripts/demo.sh
```

The demo translates a maximum with a postcondition and runs six checks covering maximum, bounded increment and modular multiply-add on both targets. Look for six lines containing `application`. Add `--qemu` to the demo to run both emulators. No model, credentials, device or Rattle bootstrap is needed. To try translation alone use `python3 -m venv .venv && .venv/bin/pip install -e .` and the launcher below.

```sh
./rattle2rust translate examples/max.rt
./rattle2rust ir examples/bounded.rt
./rattle2rust build examples/window.rt --target rv32imc
./rattle2rust test examples/median.rt --target rv32imc --qemu
./rattle2rust verify examples/bounded.rt --target rv32imc --qemu
./rattle2rust benchmark --limit 32
```

Activate `.venv` to use the installed `rattle2rust` command. The launcher activates it automatically. Pass `--out DIRECTORY` to isolate runs. Otherwise files are written under `build/<stem>` or `build/<split>`. Use a fresh directory for a new experiment. Select the architecture explicitly when comparing both. RV32IM is the default.

### What a result says

| Result | Interpretation |
|---|---|
| build | rustc and rust-lld produced an ELF for the named entry |
| test | In-domain reference vectors matched the ELF under Unicorn, and QEMU when selected |
| state | Lean equates lifted and modeled machine execution at every fuel and stop value |
| scalar | A total return and frame theorem also holds for an extracted function under the modeled calling convention |
| application | A separate Lean function derived from the source equals the extracted result throughout the represented domain. Explicit postconditions get another theorem |
| contracts | The frozen 14-function study checks both directions of domain and result equivalence, then composes them with the archived application proofs |
| End-to-end | Open for every input |

`verify` exits 0 for application success on every function, 2 for a weaker checked level and nonzero on errors. Read the named `.lean` file, its `.audit` and any `.failure` diagnostic in the output directory. The ABI uses a distinguished return address of zero for the scalar proofs. Callers must satisfy all original preconditions. The Rust output preserves them as comments and does not insert runtime checks.

## Reproduce or extend the experiments

```sh
source .venv/bin/activate
python -m unittest discover -s tests -v
python scripts/check_evidence.py
python scripts/check_evidence.py --kernel
scripts/esp32c3.sh --qemu
./rattle2rust benchmark --split dev --proofs 16 --qemu
R2R_LEAN_THREADS=3 R2R_LEAN_MEMORY=1850 python scripts/certify.py build/dev 1040
./rattle2rust benchmark --split challenge --qemu
python scripts/certify.py build/challenge 96 --state-only
python scripts/mutations.py
python scripts/compare.py
```

The fast evidence check links every archived ELF to its result, digest, literal instructions, address and audited theorem names. The kernel option also rechecks the selected modules with Lean and may take several minutes. For batches, `R2R_LEAN_MEMORY` sets Lean's memory limit in MiB per invocation. The default is 1024. Raise it on larger machines if needed. Benchmark JSON files preserve failures. `--proofs N` attempts application validation on the first N translated functions. `--qemu` in benchmark mode checks the first 16 translated functions. `certify.py` is a separate batch pass for machine theorems. The two comparison and mutation scripts update their files in `results/`. Use a separate checkout to preserve recorded observations.

```sh
scripts/setup.sh --corpus
./rattle2rust benchmark --split external --proofs 36 --qemu
./rattle2rust benchmark --split held --out build/expanded --proofs 10 --qemu
python scripts/refine.py
```

Use the frozen commit identified in the [report](REPORT.md) for the original held-out evaluation. Current reruns are follow-ups. See [pins.env](pins.env) for upstream revisions. The installer checks existing sibling checkouts and refuses a version mismatch.

## Replay the 14-function study

```sh
scripts/setup.sh --with-rattle
./rattle2rust contracts
```

This builds AnTT and its core checker, uses Rattle's own grammar on the original declarations, replays the header builders, runs both proof systems and checks seven deliberate mismatches. The contract study reads the frozen source and ELF evidence. It leaves translator coverage unchanged. The separate `./rattle2rust grammar examples/max.rt` command checks syntax only.

## Model-assisted experiment

```sh
./rattle2rust assist examples/midpoint.rt --arm A --replay results/replay.json
.venv/bin/python scripts/ablate.py
```

Replay uses prompt digests. It never contacts a service. A new prompt without a recording fails explicitly. The experiment retains the old missing rule for controlled comparison. Default translation now lowers midpoint deterministically. The CLI handles one parsed function per proposal. It cannot ask a model to circumvent a rejected contract.

For fresh local inference, install a compatible llama-cpp-python build and run `python scripts/ablate.py --gguf /path/to/model.gguf` with a Qwen-compatible chat template. For an OpenAI-compatible structured endpoint set `R2R_ENDPOINT` to the full chat completions URL, `R2R_MODEL` and optionally `R2R_TOKEN`. Use `--api` with the study or omit `--replay` on assist and pass `--record build/responses.json`. Only select a remote endpoint when authorized to send the source and diagnostics to it. The API path has not been exercised against a live service.

## Layout and licensing

- `r2r/` contains the parser, evaluator, SMT checks, model adapter, renderer, compiler, emulators, proof generator and study runner.
- `contracts/` defines sorted scalar terms and their AnTT and Lean interpretations. `frontends/rattle/` binds original declarations. `backends/rv2lean/` connects the formulas to executable proofs.
- `examples/`, `baselines/`, `esp32c3/` and `scripts/` contain source examples, hand implementations, C integration and experiment drivers.
- `results/` contains raw observations. `evidence/` contains individual RV32 ELF files, selected Lean modules, audits and a machine-readable index.
- Original project code uses the [BSD 3-Clause license](LICENSE). Rattle excerpts retain upstream terms and notices under [licenses](licenses/). Generated RV2Lean proofs include work under [RV2Lean's BSD license](licenses/RV2Lean-BSD). Dependencies and model weights remain separately licensed. The model weights are not distributed.
