# Measure real upstream Rattle MIR coverage on the frozen roster

This companion evaluation measures the pinned compiler's actual packed MIR
bodies for the exact six source modules of the 80/20 roster. It uses the
existing Campaign 6 typed MIR adapter and Lean semantics without widening
their acceptance criteria on held-out cases.

The reported stages are independent from the scalar front-end to RV32
benchmark: original compiler export, named body lookup, adapter acceptance,
and kernel-checked structured-to-normalized equality (including fault
behavior). A successful normalization theorem is not a proof of the
application's intended property, the upstream compiler or wire adapter, or
the application's machine code. Unsupported programs remain in the
denominator, with exact rejection reasons; a successful compiler export
alone never counts as machine verification.

Development compiles all six unchanged modules as a unit, since modules
contain both splits and shared helpers. It interprets and checks only the
80 development functions. The 20 held-out functions are evaluated only after
the evaluator and pinned proof implementation digests have been frozen;
the original corpus is historical, not externally unseen. The held-out run
checks the development report's implementation and source/roster bindings.

The dedicated CI uploads the actual compiler artifacts, exact source
snapshots, per-function reports, manifests and Lean audits.

## First frozen results

The development implementation was committed at
`022169030a5f7d5fae5c5a03d589ed36ca9e607b` before running the holdouts.
No evaluator, parser, source or proof-kernel change was made after freezing.
The first report is retained in `evidence/report.json`, and the dedicated CI
compares fresh module artifact hashes and per-function stage status to it.

| Stage | Development (80) | Held out (20) | Total (100) |
|---|---:|---:|---:|
| Named body from genuine compiler MIR | 67 | 17 | 84 |
| Accepted by typed MIR adapter | 10 | 0 | 10 |
| Kernel-checked normalization | 10 | 0 | 10 |
| Adapter rejected | 57 | 17 | 74 |
| Not run: original module compiler rejection | 13 | 3 | 16 |

Five exact source modules compiled. The unchanged buffers module failed on
`32.wrapping_add(read)` (literal inferred as signed i32; method not in scope);
all sixteen of its roster entries remain counted as compiler-rejected even
though the type error is in one function. This is an honest module-level
result, not evidence that each of those sixteen functions separately fails.

The first rejection reasons among the 74 exported but unsupported bodies:

| First blocked feature | Count |
|---|---:|
| Call | 35 |
| I32 local/operand type | 25 |
| Division | 6 |
| Left shift | 3 |
| Unary not | 3 |
| Right shift | 1 |
| Switch | 1 |

These categories describe the first rejection only; expanding one feature
may uncover others. The 0/20 holdout normalization result is a significant
remaining expressiveness gap. Neither the compiler's 84 exports nor the
10 normalization theorems are full end-to-end program proofs.

### Post-hoc buffer diagnostic (not the frozen result)

To distinguish the one reported compiler error from the 15 collateral
failures, we isolated the exact bytes of the `app_free` declaration into its
own compilation unit, leaving every other source byte unchanged in the
remaining unit. We did **not** fix the literal or add annotations. The
original module result above is unchanged.

The unchanged 15 remaining functions all emitted genuine MIR; the isolated
`app_free` still fails. One of these 15 passes typed MIR normalization.
Across the five original successful modules and this alternate layout,
99/100 programs therefore have named compiler-emitted bodies and 11/100
have kernel-checked normalization. These are supplemental diagnostic
counts, **not** a new holdout evaluation or machine-code proof count.
Replay details and per-program results: `evidence/buffer-diagnostic.json`.
