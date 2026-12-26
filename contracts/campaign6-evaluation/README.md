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

## Scalar source to RV32 evaluator

`evaluate.py` runs one split through separately reported stages: scalar parse
and typed AST export, compiled ELF, QEMU comparison, source totality, machine
certificate, expression equivalence and the composed `source_to_elf` theorem.
A row counts as composed only when Lean accepts that theorem on the exact ELF
bytes with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
Results that rest on native LRAT checking, and QEMU matches, have their own
statuses and are never counted as kernel proofs.

The source side is this project's **synthetic scalar AST export**. Its parser
and exporter are trusted. It is not genuine upstream compiler MIR, which is
measured separately in `contracts/campaign7-mir-evaluation`; the two sets of
counts must not be added or averaged.

First development run at `e09825e2d18d` content (Lean 4.37.1, Rust 1.90.0,
four workers), full rows in `evidence/development.json`:

| Stage, development split | Passed | Of |
|---|---:|---:|
| Parsed, exported and compiled | 80 | 80 |
| QEMU comparison (7,680 vectors) | 80 | 80 |
| Source totality, kernel only | 47 | 80 |
| Machine certificate, kernel | 59 | 80 |
| Expression equivalence, kernel only | 37 | 80 |
| **Composed source-to-ELF theorem** | **24** | **80** |

The other 56 are 21 rejected machine certificates and 35 where totality or
equivalence was not proved with the foundational axioms alone. Lean limits
are wall-clock times, so a slower or busier machine can prove fewer rows.
The held-out 20 had **not** been run at that point; the later results are in
[docs/CAMPAIGN8.md](../../docs/CAMPAIGN8.md). Hosted CI checks
the roster only; it does not run this evaluator.

Campaign 8 replaced the native LRAT route with a kernel-only one, added the
missing instructions and a separate property stage. Its development run and
limits are in `../campaign8-coverage/README.md`. The table above is kept as the
record of the first run.
