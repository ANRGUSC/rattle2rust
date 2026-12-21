# Typed application translation for the frozen 100

This study compiles each Arduino sketch to typed LLVM intermediate representation, then emits a Rattle function for each defined LLVM function. It gives us an application comparison for every [frozen sketch](../frozen.json) before RV32 instruction selection. This is a separate experiment from the [31 direct ports](../README.md), the [guest-instruction study](../aot/) and unrestricted source equivalence.

## Results

| Check | Outcome |
|---|---|
| Sketches compiled, translated and parsed | 100 of 100, including the empty template at index 9 |
| User-mode comparison | All 400 observations matched on each of RV32IM and RV32IMC. Per target, 399 reached a modeled endpoint and one matched a prefix. |
| C3 ROM boot with output over UART | 400 independently booted pairs, 800 distinct firmware image digests. The same 399 complete outcomes and one prefix matched. |
| Service calls and snapshots per target | 18,320 calls and 1,543 checkpoints across the four profiles |
| Dynamic C++ coverage in user mode | 19,787 of 41,314 RV32IM sketch text words (47.9%) |
| Static validation | 684 functions, 3,060 blocks, 13,094 operation checks, 3,060 terminator checks and 728 parallel assignments along 3,781 normal edges |
| Negative controls | 632 syntactically valid edits rejected, 200 disabled or invalid translated entries detected, 3,200 corrupted UART captures rejected by the kit builder |
| Physical boards | 0 of 100 |
| Unrestricted L4 | 0 of 100 |

Operation and terminator checks overlap for some instructions. The 16,411 source instructions also include phi nodes. Each approach has its own denominator. The [ledger](../LEDGER.md) joins the studies on the original indices.

The responsive profile ended in 93 normal returns, five deep sleep requests, one restart and one diagnostics abort. Other profiles deny selected readiness checks, introduce HTTP and clock failures or delay readiness. The endpoint of a normal run is completion of the constructors, setup and two loop calls. A matched stop is a virtual service request. None of these tests demonstrates a working network, radio or sensor.

### RAM loading through the emulated serial port

A second [UART experiment](uart.json) loaded the 800 images directly into RAM through the C3 ROM in download mode. All 400 pairs matched the expected transcripts. Of 800 uploads, 631 connected on the first try. The remaining 169 took 209 extra attempts to establish the connection. The maximum was four retries. These connection counts depend on host timing. The runner retries only before the first RAM transfer. This is a second way to deliver the same firmware, with no additional hardware coverage.

### The one partial trace

In profile 1, index 73 (SerialToSerialBTM) keeps querying a disconnected Bluetooth device. The recorder ends after 2,048 calls. [Retry.lean](Retry.lean) evaluates both RV32IM setup routines with the [instruction model](../io/RV.lean). It hides the translated side's private frame and argument operations. The observer checks service identity, arity and packed arguments. The two stack strings have separate names. The initial read-only string representations agree with both recorded post-constructor snapshots.

[RetryCase.lean](RetryCase.lean) checks a closed relation of 80 paired states. It proves agreement for every finite horizon with replies zero or one at the selected services and zero at string copy and destruction. A second theorem shows that after twelve requests, every pair of further requests under all-zero replies is a print followed by a connection query with timeout 10,000. The pair returns to the same state, so setup cannot finish in that environment. Redirecting the actual instruction at 0x10c18 from connected to println breaks the check.

The state equality in `periodic` covers both complete modeled CPUs and both frame pointers. `after_retries` checks the exact print and 10,000-timeout query, choosing reply one for that query. The `connected_after_delay` theorem proves that the reply is accepted after any number of failed retry pairs and always reaches the same pair of continuation states. It derives reply availability from the native service code and matching request alphabets, using the existing recurrent-pair certificate. For any further list of service replies, `later_connection` gives the same complete request sequence through simultaneous setup return, or the same rejection, as at the first retry. This equality alone does not establish that any suffix returns.

[RetrySearch.lean](RetrySearch.lean) searches the paired transition graph for a suffix of legal replies after the successful connection. It uses the existing checked relation size as a search budget. A candidate must pass a fresh `connectedTrace` replay on both RV32 interpreters, ending with a simultaneous return (request code zero). `completeAfterDelay` transfers that verified suffix to every retry delay. The result is existential in the replies after connection. It does not impose a completion deadline or claim that every device response sequence returns.

### Two independent waits on the original image

The pinned model returned the witness `[0, 0, 1]` after the first successful connection. Both routines requested disconnect (27), reconnect (28), then a second connection query (26), followed by setup return (0). A positive disconnect reply adds a print (25). The reconnect reply itself does not determine whether setup ends.

[RetryPhases.lean](RetryPhases.lean) proves a stronger result without relying on that search. Starting after the same twelve zero replies, `twoWaits` covers any finite number of misses before the first positive query and an independently chosen number before the second. Every print, disconnect and reconnect may return either allowed bit. Both interpreters accept the full sequence with matching service arguments and the theorem gives its exact request codes through simultaneous setup return.

`firstOffline` and `secondDisconnection` cover continued disconnection at either wait. For every finite prefix of the corresponding retry pairs, the two interpreters reach an accepted pair of states with no setup return at that boundary. The second result includes an arbitrary finite first wait and a successful first query. This gives unbounded prefix evidence even beyond the recorder cutoff. There is no deadline or guarantee that the device eventually answers positively.

The proofs assume the extracted post-constructor state, fixed stack layout, zeroed caller-saved registers, returning services and no asynchronous writes. They concern RV32IM setup under the modeled service interface. They do not cover the physical radio, the SDK internals or the subsequent event loop. Each observer step retains the original 50-step private-operation fuel and 500-instruction fuel per request search. These limits bound each individual check, while the number of retry pairs is unrestricted.

The concrete state checks use `native_decide`, which trusts Lean's native evaluator. The two finite edge certificates `firstEdges` and `secondEdges` cover the actual paired instruction paths, including the transient after the second wait's first miss. Lean checks the composition and induction over arbitrary delays. The replay prints the axioms of these results so the two native dependencies can be audited separately from the generic composition lemma `splice`.

### Replay

For a Lean-only check of the protocol, run `bash programs/ssa/replay-retry.sh`. It builds the RV32 observer and generic retry proofs, then runs [RetryFixture.lean](RetryFixture.lean). This small pair of test programs uses direct and staged arguments respectively. Native evaluation checks a closed six-state relation, successful return after an arbitrary number of disconnected retry pairs, and rejection of a one-unit timeout mutation. These hand-encoded programs test the observer independently of the sketch 73 binary. If `build/ssa/073/retry.json` exists, the same command also checks its SHA-256 against the digest from [retry.py](retry.py), compiles the original image case, and runs [RetryCompletion.lean](RetryCompletion.lean) and [RetryPhases.lean](RetryPhases.lean). Otherwise it reports a skipped image proof.

For a required image check, first build the sketch 73 artifacts as described under Reproduction, then run

```sh
python3 programs/ssa/retry.py
bash programs/ssa/replay-retry.sh --require-model
```

The second command fails if the model is absent or mismatched, if search finds no return, or if either interpreter rejects the witness. A successful run prints the actual reply suffix and the axioms of `radioReturns`, `twoWaits`, `firstOffline` and `secondDisconnection`. Only this image-specific check establishes the witness for sketch 73.

## What each check establishes

1. [frontend.py](frontend.py) checks the manifest SHA-256 and each original Git blob. It reuses [the pinned headers and compatibility declarations](../image/collect.py). 83 use C3 headers, 10 C6 and seven P4. Clang emits RV32 LLVM IR. Model-specific dependencies remain virtual. The build clock macros reproduce the first compile of index 93.
2. [ir.py](ir.py) exposes symbol addresses and gives each variadic call a separate alias with the original prototype. It drops the older inrange promise on constant indices for LLVM 19. LLVM code-generates a native reference object before scalarization. A second parse goes through scalarizer and instcombine. Both routes trust Clang, LLVM and the common preparation.
3. [lower.py](lower.py) emits typed operations in masked 64-bit slots, function calls, conditional control flow, explicit frame and memory requests and two-phase phi moves. [compile.py](compile.py) checks fragments with the pinned AnTT grammar, then compiles the Rust-compatible program with unsafe code forbidden. The wrapper and runtime are separate trusted code. Parsing alone establishes neither full Rattle elaboration nor an AnTT contract proof.
4. [validate.py](validate.py) parses the emitted text with tree-sitter and compares its [symbolic semantics](semantics.py) with the prepared LLVM in every block. It compares request order, argument values, stores, calls, branches, returns and phi operands. It uses arbitrary width-correct incoming slots and fresh shared replies. Of 55,506 equality checks, 508 required an explicit Z3 query. Unsupported cases and solver uncertainty fail the run. Address lookups are pure. Memory, floating point helpers and SDK effects are abstract actions. Only normal invoke successors are covered. The model assumes defined operations, valid bounds and shifts, sequential execution and no unwinding. It omits concurrency, LLVM poison and provenance semantics.
5. [Control.lean](Control.lean) proves that resolving every phi operand in the old register file agrees with reading temporary slots before assigning destinations, including cycles. [control.py](control.py) checks the exact per-program graph hashes and generates the concrete propositions. The Lean kernel checks all 100 lists using decide +kernel. The campaign theorem quantifies over every finite transfer schedule given the same intervening effects and edge selections. The extraction, symbolic checker and compiler still lie outside that theorem.
6. [run.py](run.py) links the C++ code and port at disjoint addresses. In a fresh process for the port it zeros the original executable section while retaining data, symbol identities and the shared virtual device ABI. Both sides produce ordered calls, argument words, replies, selected UART and RMT buffer contents, and snapshots of modeled mutable globals. The comparison normalizes values in the local address range to a marker, which can hide local pointer identity and coincident numeric differences. This is a projection, with 28,909 bytes of declared global views across the cohort. Stack, heap, asynchronous tasks and most external object behavior are outside it.
7. [board.py](board.py) links both implementations for native ESP32-C3 SRAM using the ROM UART for output. Each translated image has the native sketch text erased. Each member of the pair boots separately in Espressif QEMU, and the host compares full decoded observations. The C3 addresses differ from user mode, so the cross-target comparison uses endpoint and call count. The [RAM trial kit](c3/) also checks tags and binary digests and supports direct serial loading.

## Evaluation history

The [protocol](PROTOCOL.md) retained all original paths and the 80/20 split. The first translation and device harness were frozen before this pass over the 20 evaluation programs. The split had already been exposed by earlier studies. [First evaluation](held-first.json) reached the ready boundary on 19 of 20. On index 83, httpUpdateSecure, both versions waited on a clock that never synchronized. A clock model with delayed synchronization fixed that case. All other evaluation records were identical. The later symbolic validation, proofs and hardware preparation are follow-up analyses.

During ROM trials, linking the full ROM symbol table redirected a virtual reset query in index 16. Only the two UART symbols are now imported. Index 8 originally used an unwritten six-byte MAC buffer. Both virtual interfaces now initialize that buffer and independently check the four computed priorities, 0x123450 through 0x123453. This changed one development record. Rebuilding in a different directory exposed the Clang timestamp issue in index 93. Pinning the original timestamp preserved that sketch's original IR hash. No .ino file or manifest entry changed.

## Reproduction

Use the [pinned toolchains and environment](../image/README.md#reproduction), the Rattle checkout in RATTLE_DIR, Clang 15.0.1 on PATH or in CLANG, libLLVM-19.so and the Rust 1.90.0 riscv32im and riscv32imc bare-metal targets. The checked run used Python 3.12, pyelftools 0.33, tree-sitter 0.27.0, tree-sitter-rust 0.24.2, z3-solver 5.5.0.0 and esptool 4.9.0. Run from the repository root.

```sh
bash programs/ssa/all.sh
python3 programs/ssa/c3/pack.py build/paired-ram
python3 build/paired-ram/trial.py verify
```

The first command rebuilds both partitions, compares the six source, execution and static-validation reports, checks both Lean studies, rebuilds all 800 C3 images and checks the remaining two reports. The kit builder requires a fresh output directory. See [the operating notes](c3/README.md) for serial emulation and board trials.

For a quick check of the committed reports without a cross toolchain, run the following command.

```sh
python3 -m unittest discover -s tests -p test_ssa.py
```
