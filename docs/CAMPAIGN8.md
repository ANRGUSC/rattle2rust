# Campaign 8: verified compiler output over the 100 programs

The [roster](../contracts/campaign6-evaluation/roster.json) fixes 80 development
and 20 held-out programs. Three counts are kept apart and are never added or
averaged. A row counts only when Lean's kernel accepts the theorem with no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`.

| Count | Development, first run | Development, now | Held out, one run |
|---|---:|---:|---:|
| **Normalization** of the genuine compiler MIR | 10 of 80 | 79 of 80 | 20 of 20 |
| **Translation**, genuine MIR = exact ELF, all inputs | not run | 79 of 80 | 20 of 20 |
| **Translation**, project scalar AST = exact ELF, all inputs | 24 of 80 | 80 of 80 | 20 of 20 |
| **Property**, exact ELF meets the written contract, all inputs | not run | 80 of 80 | 20 of 20 |

## What is not covered, by cause

| Cause | Development | Held out |
|---|---:|---:|
| The Rattle compiler rejects the declaration, so there is no MIR (`free`, the literal in `32.wrapping_add(read)` is typed `i32`) | 1 | 0 |

`free` still has the scalar translation and the property proof. The 56
development programs without a proof in the first run were 21 with unsupported
instructions and 35 whose goals needed a native axiom or a form the prover could
not read. All 56 are closed. Both tools still reject loops, memory, aggregates,
generic or indirect calls and compressed code; no program in this roster has them.

## The held-out run

- **Frozen at** `db6db8ceeff051e75342d78bb89b4ddbed25c221` on `multi-agent`, after
  the review. Run once from a clean checkout of that commit on December 26, 2026,
  with two workers: 157 seconds for the scalar evaluator, 117 for the MIR one.
  Both evaluators check that their files equal that commit.
- **Reports:** [scalar and property](../contracts/campaign8-coverage/evidence/held-out.json),
  [genuine MIR](../contracts/campaign8-mir/evidence/held-out.json). The ELF hashes
  agree between the two. QEMU agreed on 1,920 vectors, which is separate evidence.

What this result does and does not show:

- The 20 were held out from this campaign's tuning. They are not new external
  programs. The project wrote all 100 ports, and earlier campaigns ran them, so
  this is no estimate for other people's code.
- Campaign 7 had already published why its older adapter rejected all 20
  held-out bodies (17 in its frozen run, the other 3 in a later diagnostic). The
  features added here were chosen from development programs.
- `depth`, a held-out program, is called by the development program `slice`, so
  its body was inlined there during development. While searching, the reviewer
  saw one contract line of `abs`. Nothing was changed because of it.

## Trusted

Lean's kernel, the ELF selector and RV32IM model, the MIR semantics, the
`rattlec` wire decoder and `adapter.py`. For the scalar translation also the
project's parser and exporter, and for the property the exporter of the written
contracts. The contracts were written by hand for the ports: they do not prove
that a port equals the original library. Details:
[coverage](../contracts/campaign8-coverage/README.md),
[genuine MIR](../contracts/campaign8-mir/README.md).
