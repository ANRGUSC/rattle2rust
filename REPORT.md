# Rattle2Rust research report

**18 December 2026 · RV32IM and RV32IMC**

## What the experiment establishes

Anthropic's [pinned implementation](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#L25) targets x86-64 Linux. A small scalar subset can be translated through no_std Rust and LLVM and executed on two 32-bit RISC-V instruction sets. RV2Lean checks the bytes independently of rustc. Of 96 screened upstream declarations, 18 now run on both targets and 16 have application proofs on both. Fourteen of those 16 have explicit postconditions checked in Lean.

The [contract study](docs/Rattle2Rust-Contracts.md) adds proofs on both sides of a shared language for all 14. Both AnTT kernels checked 179 statements covering grammar, native semantics, standalone clauses and scalar headers elaborated through Rattle’s AnTT interface. Lean derived the scalar operations from the shared laws and verified both RV32 variants for all 14 contracts. The optimized Rust arithmetic implementation and the identification of data across proof assistants remain trusted. The restricted host supplies the signatures and modes. Whole-crate resolution and MIR simulation remain open.

## Source comparisons, AnTT and ESP32 programs

[100 bounded embedded ports](diverse/) passed on both targets. [Source comparisons](diverse/upstream/) compile the pinned C-family and Rust bodies in adapters and check optimized LLVM return values against Rattle. All 100 pass under the documented domains and environment models. This leaves source-level undefined behavior, omitted effects and compiler correctness outside the proof.

[Both AnTT kernels](pilot/) checked 56 equivalences between elaborated Rattle contract clauses and translated Lean predicates across the original 14 functions on both targets. They also checked all 200 Lean machine-correspondence theorems for the diverse ports. These results use excluded middle. Z3 checks the functional results for those ports.

The [ESP32 program benchmark](espbench/) contains 100 manual Rattle ports from one Espressif release. [79 of 80 development sketches](espbench/results.json) and [20 of 20 held-out sketches](espbench/held/results.json) matched the original sketches’ simulated device traces in QEMU on both targets. The remaining [Preferences example](espbench/partial/) has separate error-path and repaired-reference checks. The [C interface](espbench/board/) exposes a program as a static firmware library. These stateful tests provide finite replay evidence. The scalar proofs above do not extend to complete sketches.

## Subsequent embedded study

The [embedded experiment](embedded/README.md) is separate from the historical datasets below. We froze the selection of 100 ESP32-C3 register layouts at commit `552999b`, before the translation changes. All 100 scalar ports passed on both targets, with 200 exact Lean contracts and 600 AnTT header statements. Both emulators executed 25,600 field vectors each across both architectures. The selector sampled distinct fields from one family. These numbers do not estimate general Rattle coverage.

Five stateful programs also passed 41,598 event comparisons across the two targets in QEMU. The linked step functions have Lean machine correspondence and separate SMT transition checks. The full stream I/O path has emulation evidence only.

## Datasets and denominators

Each row below counts source functions. Both targets had to succeed. Every translated function also compiled to a host object. Execution counts are individual input and target pairs. The same cases are reused between emulators when selected.

| Study | Attempted | Parsed | Translated | Dual RV build and test | Unicorn | QEMU |
|---|---:|---:|---:|---:|---:|---:|
| Generated development | 1,040 | 1,040 | 1,040 | 1,040 | 133,120 | 2,048 |
| Generated stress families | 96 | 96 | 96 | 96 | 12,288 | 2,048 |
| Upstream library, examples and tests screen | 36 | 9 | 8 | 8 | 970 | 970 |
| Compiler, first frozen pass | 60 | 17 | 5 | 5 | 640 | 640 |
| Compiler, after inspection | 60 | 17 | 10 | 10 | 788 | 788 |

Only the last row replaces an earlier row. Counting the compiler once at its latest coverage gives 1,154 successful sources out of 1,232 attempts, 2,308 ELFs, 147,166 Unicorn executions and 5,854 QEMU checks. **Keep the generated and upstream rates separate.** The success rate on the final upstream screen is 18/96, or 18.75%. The large synthetic set measures combinations of rules we intentionally support.

- Development includes 16 basis functions and an 8 × 8 × 16 grid of composed expressions. The 1,040 source variants yield 988 distinct text hashes per architecture. Algebraic simplifications cause collisions. The six stress templates cover debounce, packet fields, clipping, three fixed taps, lookup and midpoint with shifts. Each has 16 variants. These were authored for the project, with no independent blinding.
- The upstream screen selects isolated, top-level, single-line signatures with one to three u32 or bool parameters and a scalar return. It skips dialects, error directories, macro-containing files and several annotation or extraction patterns. The precise filter and file order are in r2r/corpus.py. Source locations and verbatim snippets appear in the JSON. These denominators say nothing about the proportion of full Rattle projects supported.
- The 36 development fragments include core tests, one library implementation and a prover example among the eight successes. These cases were used to tune rules. External proof repairs were performed after the initial compilation measurement, including the half-word swap and flag lemmas.
- Commit `0018e3066bbb9e1979f70f797ad2ca80587acebd` froze translation before the compiler-family run. Compiler sources were separated from the library/test pool. This was a project-internal holdout, with no guarantee against exposure during model training. The frozen run produced seven scalar proofs, three kernel resource failures and zero application proofs out of ten ELFs. See results/held.json. No follow-up is counted as a blind result.
- After inspection, Boolean contracts, product clauses and natural subtraction added five functions. Application proofs cover has, lower_row, only_if, word_above, half_way, alike, alone and latter on both targets. The other two are mixed and digit. Of the 50 compiler failures, 43 were rejected by the fragment parser and seven during validation. External specification references, richer types, unsupported operations and control flow remain major barriers. The second pass and later proof retries are in expanded.json and refined.json.

## What Lean checked

The proof index assigns the strongest selected result per ELF. Levels are cumulative. Each machine theorem relates the lifted execution to the byte-addressed machine model for arbitrary stop and fuel. A scalar theorem adds modeled termination, the return value of an extracted function, an unchanged ABI frame, memory and events. For application success, a separately emitted Lean expression from the source must match the result for every representable input satisfying the encoded preconditions. Boolean arguments are 0 or 1. A restricted domain must have a concrete inhabitant. An explicit postcondition, when present, must also be proved.

| Evidence | Generated development | Stress | Upstream development | Compiler after improvements |
|---|---:|---:|---:|---:|
| Linked and tested ELFs | 2,080 | 192 | 16 | 20 |
| Machine correspondence | 2,080 | 192 | 16 | 20 |
| Scalar or better | 1,824 | 0 | 16 | 17 |
| Application equality | 32 | 0 | 16 | 16 |
| Explicit postcondition | 0 | 0 | 14 | 14 |
| Scalar correspondence for re-elaborated headers | 0 | 0 | 14 | 14 |
| End-to-end Rattle correspondence | 0 | 0 | 0 | 0 |

The three development scalar runs completed 60, 300 and 1,464 ELF checks. The final run stalled during the last group of 256 rotate-based variants, which retain their checked state theorems. Across the entire index, 2,308 ELFs have state correspondence, 1,857 have scalar results or better, and 64 have application theorems. All selected results passed byte and dependency checks. No second full kernel pass was used to derive these counts.

Application validation targeted the 16 basis functions and the 18 successful upstream functions, 64/68 ELFs. The remaining generated combinations were not subjected to a full application-proof campaign. Stress cases have completed state proofs only. An attempted scalar batch for these cases was interrupted under memory pressure. A state proof alone does not establish termination. Among the compiler ELFs, both mixed binaries and compressed digit exceeded the scalar proof memory budget even at 1,800 MiB. Their state proofs succeeded. The other digit binary has a scalar proof. A missing bridge is inconclusive about correctness.

The 28 explicit postcondition results cover all inputs of the encoded domains. The follow-up rechecked these 28 Lean certificates and established both directions of input and candidate-output equivalence. There are three explicit preconditions and eleven unrestricted typed domains. Lean also proves that every decision is preserved in any scalar model satisfying the stated primitive laws. No restricted domain or full Rattle program is counted as verified by this step. The independent negative controls changed a bound, operand order and a negation. Both checkers rejected all three. Z3 still checks source definedness and non-vacuity at translation time, outside the proof kernels.

The scalar ABI uses a return address of zero. The QEMU caller exercises ordinary returns. Proof scripts prohibit placeholders and audit theorem dependencies against propext, Quot.sound and Classical.choice. The evidence checker independently compares addresses, instruction bytes, digests and audited names with the archived ELF. See docs/architecture.md for the trusted base. Immutable upstream pins and generated proof statements are part of the evidence.

### Negative controls

Three changes were each compiled for both architectures. Maximum became minimum, multiply-add subtracted its bias, and bounded increment added two. Z3 found counterexamples in all six target cases. Differential execution found six mismatches. All six still admitted scalar machine proofs and none earned the application theorem. This is why the extraction and source-level counts are separate. Failure to close a Lean proof by itself is not a counterexample.

## Model ablation

Ten hand-selected tasks on RV32IM used the same local Qwen2.5-Coder-0.5B-Instruct Q4_K_M model, greedy decoding, a fixed seed, grammar-constrained JSON and at most 96 completion tokens per request. The direct arm generates one expression inside a controlled wrapper. All arms share the source parser, validation and execution gates. Four tasks use midpoint, deliberately unavailable in the deterministic baseline. The model can propose it inside a constrained expression. The comparison measures rule recovery on this narrow gap. It cannot measure open-ended program synthesis.

| Arm | Accepted | No model request | Logical requests | Total prompt and completion tokens |
|---|---:|---:|---:|---:|
| A · direct expression | 8/10 | 0 | 10 | 1,369 |
| B · deterministic before promotion | 6/10 | 10 | 0 | 0 |
| C · hybrid, one proposal | 8/10 | 6 | 4 | 526 |
| D · hybrid with diagnostics | 8/10 | 6 | 8 | 1,176 |
| E · hybrid with Lean acceptance | 5/10 | 5 | 14 | 2,165 |

C recovered two midpoint variants. D used four additional requests without another success. E had a stricter acceptance criterion and up to three rounds, including a possible deterministic first round. Its five successes all used existing rules. One proof attempt hit a process resource limit. No evidence here shows that formal feedback improved model repair. The paired tasks are too few and too correlated for a general model ranking or a cost-effectiveness claim.

After promotion, the deterministic generator passed all 10 pilot programs on both targets without model requests. Those 20 observations reuse the pilot tasks. They are a regression check. The model was useful for proposing a reusable expression, but a human-designed rule for the same Rust method would also have sufficed. Responses were cached across arms. The 36 logical requests used 23 distinct prompts and 3,368 physical tokens, with zero API charges. Local compute and engineering time were not priced. Recorded per-row retries count requests beyond the first request. Cached wall times cannot support a fresh inference latency comparison.

The model [weights](https://huggingface.co/Qwen/Qwen2.5-Coder-0.5B-Instruct-GGUF/tree/ebb2015119c907b064c512bf053e945850b5875f) had SHA-256 `1d9614638d18024d0fbb36575a15f1302a3adf044df10345688ec4f6e1c4ff32`. We used llama-cpp-python 0.2.62. The original ablation and response records remain in results/ablation.json and results/replay.json. Two formal-feedback paths changed after the proof fallback was improved. Replay refuses unknown prompts. The follow-up used the same GGUF model for four new prompts (642 tokens). Their answers are in results/replay-additions.json. The updated pilot in results/ablation-current.json had the same acceptance counts in all five arms. The replay driver loads both recordings.

## Runtime and generated code

The comparison pairs five kernels with handwritten C and Rust using 64 matched inputs each. C used Clang 19 at -Os. Rust 1.90.0 used opt-level=s, panic=abort and overflow checks. Text sizes are sums across the five functions. Dynamic instructions are per-input means averaged equally across functions.

| Implementation | RV32IM bytes | RV32IMC bytes | Mean instructions on either ISA | Host median across five loop timings |
|---|---:|---:|---:|---:|
| Generated Rust | 100 | 64 | 4.525 | 1.786 ns |
| Handwritten Rust | 104 | 66 | 4.653 | 1.705 ns |
| Handwritten C | 100 | 64 | 4.525 | 1.732 ns |

The paired figures are descriptive. Host loops include call and harness overhead and were timed under variable load. Dynamic instruction counts omit cache behavior and cycle costs. The small binary sizes exclude runtime startup and firmware. No physical-device throughput or energy measurement was made.

| Pass | Total source translation time | Wall time | Largest observed child RSS |
|---|---:|---:|---:|
| Development | 560 ms | 232.68 s | 753 MiB |
| Stress | 86 ms | 7.02 s | 90 MiB |
| Upstream development | 42 ms | 3.38 s | 97 MiB |
| Compiler freeze | 40 ms | 70.48 s | 1,038 MiB |
| Compiler follow-up | 137 ms | 80.98 s | 1,027 MiB |

The development pass includes 32 application checks. Stress excludes the subsequent machine-proof batches. The external development wall time covers the build and tests only. Separately recorded external proof durations sum to 47.51 seconds and exclude earlier unsuccessful experiments. Multiple experiments ran concurrently. The peak is the largest child process RSS, not the aggregate process tree. JSON contains per-row translate, link, emulation and proof times where measured, per-batch compiler durations, text sizes, hashes, failure messages and resource counters. These are engineering observations, not a controlled speed comparison.

## Reproduction notes

The 16-test unit suite and the six-case one-command demonstration passed locally. The ten example files contain twelve functions. All 24 example ELFs passed Unicorn and QEMU. Eighteen reached application, four reached scalar only and two reached state only. The examples overlap development work and do not contribute to the benchmark totals. The GitHub Actions workflow is provided but has not run on GitHub.

Development scalar batches used 34.22, 108.60 and 476.49 seconds to their last completed checkpoints. State batches checked 1,600 overlapping development ELFs in 149.94 seconds and all 192 stress ELFs in 20.25 seconds. These timings omit work after the last saved checkpoint. The largest child RSS in those five batches was 838,476 KiB. Counts use completed rows and avoid double-counting. For new runs, scripts/check_evidence.py checks the archive and scripts/examples.py rebuilds every example.

## Remaining research risks

The next experiment is to compare the re-elaborated headers with the compiler’s exports from the original crates, including contextual bindings, inferred allowances and target restrictions. A separate proof must connect typed Rattle bodies and MIR to the Lean source expressions. The upstream bootstrap documents 32 GiB of memory and four to six hours on 12 cores. AnTT and antt-core built successfully in the 9.7 GiB environment with reduced compiler parallelism. Full Rattle bootstrap and native source execution remain outstanding.

The C caller and generated RV32IMC object passed four integration checks under QEMU user mode. ESP-IDF and a physical ESP32-C3 were unavailable. Board bring-up and revalidation after final firmware relocation remain necessary. See docs/coverage.md for the feature inventory and next experiments.
