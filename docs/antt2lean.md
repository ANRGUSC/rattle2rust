# Cross-check AnTT clauses against the portable evaluator

The optional [antt2lean](https://github.com/ANRGUSC/antt2lean) command
uses a separate frontend. AnTT elaborates the original contract expressions,
and antt2lean decodes the resulting kernel export and emits Lean definitions.
For every input and possible output, Lean compares the exported domains
and relations with the predicates from our existing portable evaluator.
Ordinary translation, compilation and the original contract study remain independent.

Use the normal Rattle2Rust environment with Lean on PATH and a checkout of
the Rattle revision from `pins.env` at `../rattle` (or set RATTLE_DIR).
Install the pinned translator in the environment used by the launcher.

```sh
.venv/bin/python -m pip install 'git+https://github.com/ANRGUSC/antt2lean.git@6951d406d9de5a2f025c99c96c20af80804e2c36'
(cd "${RATTLE_DIR:-../rattle}/antt" && cargo build --locked --release -p antt-export -p antt -p antt-core)
./rattle2rust antt2lean --both
./rattle2rust antt2lean examples/bounded.rt --out build/bounded-check
```

With no file, the command checks the 14 archived functions from
`evidence/contracts/contracts.json`. The bridge re-parses each clause and
requires agreement with the archived tree before invoking AnTT. With a file,
it checks one scalar function with an explicit postcondition in the existing
portable contract grammar. The `--both` switch adds a fresh cache replay in
both AnTT kernels. The default uses the exporter and Lean.

Inspect `Lib.antt`, `Contracts.lean` and `report.json` in `build/antt2lean`
or the selected directory. A successful replay checks 28 equivalences for
the archived cohort, including 11 unrestricted input domains. The proof
concerns isolated predicates, assumes the upstream primitive mappings, and
does not check whole-crate resolution, machine code, function bodies or effects.
Use the existing `contracts` command for the separate RV2Lean evidence.
