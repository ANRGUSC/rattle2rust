# Source comparison

These templates compile functions from the pinned source files. Placeholders such as `@dot@` insert the function at its frozen line verbatim. A numeric suffix identifies a helper in a pinned file. The surrounding declarations, input packing and result observations are handwritten. They model the listed scalar configurations. Inspect them when judging applicability to a real deployment.

Use the repository environment plus Clang 19 and the Rust 1.90 RV32IM toolchain.

```sh
pip install -r diverse/upstream/requirements.txt
SOLVER_MS=600000 python diverse/upstream/prove.py build/references dsp.cpp control.cpp network.rs
```

The first argument names a source cache. Missing files are fetched and checked against the frozen hashes. Generated translation units, optimized LLVM and a results file go in build/upstream. Each row checks that the domain is inhabited, verifies modeled arithmetic guards and compares the LLVM return value to the symbolic Rattle port. A passing row has two unsat results. An error or timeout leaves the row open.

This is conditional translation validation. The source compiler, its optimization and language semantics, adapters, input domain, Python interpreters and Z3 are trusted. The C-family snippets use Clang's RV32 C++20 mode, including its signed shift behavior. The checks do not prove source-level absence of undefined behavior, pointer validity, whole-library equivalence, side effects, or a link from LLVM to the Lean kernel. The scalar benchmark remains separate.
