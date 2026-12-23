# Campaign 6 evaluation: frozen 80/20 roster

The prior `diverse` benchmark contains 100 bounded scalar ports from six
application domains. This roster freezes all 100 for Campaign 6 before adding
the new theorem or MIR semantics. SHA-256 pins the benchmark table and six
source modules at main commit `b0ce58ab1b5b4e2052d4dbe0e8a188b8e6a84b5c`.
The split uses salted SHA-256 ranks within each category, with proportional
largest-remainder allocation. The 20 holdouts are not new external programs:
the project has seen the corpus before. They are holdouts for this campaign,
not a claim of independent generalization.

| Domain | Development | Held out |
|---|---:|---:|
| Buffers | 13 | 3 |
| Control | 13 | 3 |
| Network | 13 | 4 |
| Scheduling | 14 | 3 |
| Signal | 14 | 4 |
| Structures | 13 | 3 |
| **Total** | **80** | **20** |

Run from repository root:
```sh
python3 contracts/campaign6-evaluation/freeze.py --check
python3 contracts/campaign6-evaluation/test_freeze.py
```

The AST census uses the existing closed scalar parser, including any inlined
helpers. The conservative `campaign5_chain_shape` predicate asks whether the
AST is a nonempty chain of just the six Campaign 5 operations on an accumulator
and one unchanged second input. None of these 100 functions have that exact
shape. This is an AST census, **not** a validator run, proof failure count, or
measure of actual machine-code coverage. It helps prioritize expressiveness.

## Evaluation protocol

1. Develop the general CFG/RV32 theorem and MIR semantics on development
   examples. Do not selectively edit or replace the held-out roster.
2. Freeze implementation commit(s) before running the holdouts; record those
   exact commits, toolchain and artifact digests, and the actual proof command.
3. Report results by split and category; distinguish source parse/export,
   MIR semantics, machine-code validation, kernel-checked composition and
   QEMU differential replay. Report unsupported or failed cases explicitly in
   the denominator. No QEMU-only pass counts as machine-code certification.
4. For a full source-to-machine claim, audit the exact theorem and axioms, and
   bind source, MIR export and certified ELF bytes to that theorem. Document
   any trusted compiler/exporter, external environment, admissible inputs,
   termination or ABI premise. Preserve negative controls.
5. If a holdout failure informs changes, report the first result independently
   of subsequent fixes. New independent external programs are needed for
   further generalization evidence.

This change establishes only the roster and guards against accidental drift.
It does not certify any of its functions under Campaign 6.
