# What the 14 handwritten application ports establish

For the additional source-translated ports, see [storage](../storage/). The [row-by-row ledger](../LEDGER.md) separates handwritten ports from the [instruction translation](../image/). All 14 ports were checked against the pinned C++ with host fixtures, then run through the shared Rattle grammar and Rust backend. The original 11 were development cases. The three wakeup programs came from the already exposed evaluation set.

**Scope.** The observations are ordered device operations, both arguments and prescribed responses, plus designated persistent state. Text, handles, constants and peripheral identities are normalized by the adapters. These are contracts for a specific environment. The results exclude the implementation of the SDK, real hardware effects, source-language undefined behavior outside the domain, physical timing, and arbitrary interference during a device call.

## Ten finite models

[explore.py](explore.py) builds the unmodified sketches against the [touch](../touch/original.cpp) or [general](../apps/original.cpp) C++ fixture with UBSan. Starting from cold boot, breadth-first exploration extends a shortest prefix for each new exported state. Each prefix is replayed with the inputs in forward and reverse order. The cold row maps non-setup requests to setup. A setup in a later row reboots. State consists of the exported words padded to 128 words. This relies on the export containing all history that affects future behavior. Reordering probes tests that assumption without proving it for hidden C++ state.

[Complete.lean](Complete.lean) checks that every input has a transition from every represented state, that every target exists and that the extracted Rattle command consumes the entire call trace and produces all 128 target words. Its induction proves the compiled command produces the sequence of expected states for **every finite list of input indices**. The general induction is kernel checked. Each [table instance](results.json) uses native_decide and trusts Lean's native compiler. There are 4,247 cells and 1,891 distinct combinations of prestate, event, trace and target index. The cold row includes repeated boot cells.

| Programs | Finite alphabet or boundary |
|---|---|
| TouchRead, TouchButton | Listed readings around 40 and the endpoints in the fixture, plus applicable callback events |
| TouchInterrupt, TouchButtonV2 | Both callbacks, polling and all modeled status bits |
| SerialToSerialBT, CIBoardsTest | Four availability combinations times 256 data values, plus boot |
| SimpleNode, SimpleCLI | Five Thread roles or just CLI initialization and polling |
| ConsumerControl | High and low input, edge-triggered media reports |
| MinimalDiagnostics | Up to three failed connection checks, then success, and either result of starting diagnostics |

## Three retained-counter applications

[The wakeup proof](../wake/Correspondence.lean) starts with two separately generated inputs.

1. [source.py](../wake/source.py) compiles the hash-checked original C++ with the freestanding [call adapter](../wake/abi.cpp). It lifts the optimized RV32 setup block into [Lean equations](../wake/Source.lean). This small reader accepts typed SSA operands, the specified global accesses, guarded signed increment, wrapping add, unsigned comparison, selection, calls, and a final nonreturning sleep. Other operations fail extraction. The compiler, preprocessing, adapter and reader are trusted.
2. [emit.py](../wake/emit.py) generates [command trees](../wake/Trees.lean) from the Rattle sources. The proof uses their executable semantics and continuation lowering. The parser and extraction are trusted.

[TraceIR.lean](../wake/TraceIR.lean) proves the optimized unsigned range test implements the wake-cause classification, then derives each device trace. The three [timer](../wake/Boot.lean), [external](../wake/External.lean) and [touch](../wake/Touch.lean) proofs check those traces and the retained counter against the compiled Rattle commands. The final theorem quantifies over every finite sequence of 32-bit wake causes and pad readings whose length plus the nonnegative initial count is at most 2,147,483,647. It uses neither native_decide nor an SMT oracle. The observable state after sleep is bootCount. The ordinary touchPin global does not survive a deep sleep in this model.

The external example uses EXT0 and virtual GPIO 33. Touch uses the default threshold 500 and a pad limit of 15. Each setup ends on the first sleep request. [Controls](../wake/controls.py) perturb the timer duration, RTC polarity and touch threshold, exercise the signed overflow boundary and check rejection of unsupported IR.

## Queue

The [queue fixture](queue.cpp) compiles the unchanged FreeRTOS sketch. The producer runs to its next availability poll. The consumer runs to its next receive or yields on an empty receive. We assume successful queue and task creation, a single producer, atomic copy operations, a ten-entry FIFO, nonnegative signed UART availability, zero to ten free slots, successful send after reserving space, and messages of 1–63 arbitrary bytes with a terminating NUL. The input count is narrowed to eight bits before truncation to 63. An embedded zero shortens the visible echo. A blocked receive has length zero in the adapter. The port scratch words start and end at zero.

[queue_binary.py](queue_binary.py) checks setup, polling and each task iteration. The [separate scheduling study](../image/README.md) preempts the actual compiled task bodies at instruction boundaries. It also proves FIFO accounting for the model. These results leave a proof connecting all interleavings to the event-atomic port open.

## Paired RV32IM machine code

The [ten pairs](pairs.json), [queue pair](queue.json) and [three wakeup pairs](../wake/binary.json) each link the GCC-compiled C++ fixture and the rustc-compiled Rattle port into one ELF. [pairs.py](pairs.py) and [binary.py](../wake/binary.py) read actual instruction words and symbol addresses, enumerate both feasible sides of branches and compare the resulting bit-vector expressions. Unsupported reachable instructions, uninitialized loads, unknown control transfers, solver timeouts and exceeded bounds fail the check. The stack top is fixed at 0x80000. The wrappers supply disjoint storage and modeled host returns. Caller-saved registers can change across calls.

For the ten event-driven sketches the checker quantifies over all Boolean persistent flags, including unreachable combinations. Setup starts from the ELF initialization and zero port state. Device returns include arbitrary 32-bit readings or role codes, independent bytes and Boolean availability values, at most one I²C byte per request and zero to three connection retries. It checks callback addresses and compares all declared state and ordered calls. Separate satisfiability queries require that **both** binaries can realize each cell in the Lean table with the same symbolic inputs. For wakeup the comparison observes the counter and ten operations through the modeled sleep boundary. Queue uses the domain above.

The queries found no unequal outcomes in the specified domains. Every pair also had an instruction changed in memory and the checker detected an observable difference. These are solver results. They trust the executable loaders, Python decoders, symbolic execution, host contracts and Z3. The Lean proofs do not certify the solver or either compiler. [Reproduction instructions](../image/README.md#reproduction) include both studies.
