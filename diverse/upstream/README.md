# Source comparison

These templates compile functions from the pinned source files. Placeholders such as `@dot@` insert the function at its frozen line verbatim. A numeric suffix identifies a helper in a pinned file. The surrounding declarations, input packing and result observations are handwritten. They model the listed scalar configurations. Inspect them when judging applicability to a real deployment.

Use the repository environment plus Clang 19 and the Rust 1.90 RV32IM toolchain.

```sh
pip install -r diverse/upstream/requirements.txt
SOLVER_MS=600000 python diverse/upstream/prove.py build/references
python diverse/upstream/audit.py --record
git diff -- diverse/upstream/results.json
```

The first argument names a source cache. Missing files are fetched and checked against the frozen hashes. Generated translation units, optimized LLVM and a results file go in build/upstream. Each row checks that the domain is inhabited, verifies modeled arithmetic guards and compares the LLVM return value to the symbolic Rattle port. A passing row has two unsat results. An error or timeout leaves the row open.

This is conditional translation validation. The source compiler, its optimization and language semantics, adapters, input domain, Python interpreters and Z3 are trusted. The C-family snippets use Clang's RV32 C++20 mode, including its signed shift behavior. The checks do not prove source-level absence of undefined behavior, pointer validity, whole-library equivalence, side effects, or a link from LLVM to the Lean kernel. The scalar benchmark remains separate.

## Recorded scope

[All 100 comparisons](results.json) passed for the modeled return or state projection. The compiler inputs contain 44 C-family and 56 Rust benchmark bodies. The comparison applies to the compiled adapter, including its input conversions. It does not establish equivalence of every effect of the unmodified implementations. The two negative controls require a result mismatch and a no-wrap violation to produce counterexamples.

* DSP uses scalar CMSIS implementations, fixed block lengths, saturation helpers and the stated coefficients. Park products at one half fit their sums and differences. ADC gain inversion succeeds at unity. The PWM clock is 16 MHz. Servo angle mode observes the requested pulse width before the write. The tick write assumes a valid channel.
* The networking model provides parsed lengths, flags, network byte order, addresses and selected timer fields. The MAC example repeats the first octet, which determines the multicast bit. Logging is omitted.
* FreeRTOS and Zephyr use single-core snapshots and no-op scheduling hooks. The state adapter recodes scheduler constants. Rust timing uses the selected tick rate, snapshot reads and no interleaving across the compiler fence.
* Queue adapters model reads of indices with no intervening updates. The grant consumer observes only the offset or size. The packet buffer assumes sufficient metadata slots and a consistent free span. Slice enqueue uses zero-sized elements and requests through capacity. Data copies and allocation lifetimes are outside this observation.
* Container adapters give the extracted methods small storage and scalar lane operations. The heap includes upstream sift and hole handling. The vector index dispatch covers all four positions. The set model uses one 32-bit block. Only the selected rectangle dimensions and outputs are observable.

Review [domain predicates](prove.py) and the templates together. The LLVM interpreter explores both sides of branches, handles local byte storage, table reads and overlapping moves, and charges an unresolved path against definedness when the visit bound is exceeded. Its guards are specific to this integer subset. They do not model every LLVM attribute or metadata constraint. Run `python diverse/upstream/audit.py` for an offline consistency check. Use the commands above to actually compile and solve.
