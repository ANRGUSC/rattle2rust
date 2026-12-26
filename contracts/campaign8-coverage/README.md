# Campaign 8: kernel-only proofs over the development programs

`bv_kernel` closes bit-vector goals like Lean's `bv_decide`, but without its
native-evaluation axiom. Every theorem here depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## How it works

1. `bv_normalize` and Lean's own reflection turn the goal into a
   `BVLogicalExpr`. Both emit ordinary proof terms.
2. `BvKernelCore.lean` holds a small bit-blaster written so that the *kernel*
   can run it: raw recursors, `Nat` primitives, continuation-passing style.
   Shared subterms are blasted once. `unsat_of_check` is its soundness theorem.
3. CaDiCaL only suggests a refutation. Its trimmed LRAT hints become a proof
   term in which a clause is an implication between literal equations, so the
   kernel checks each resolution step by type checking.
4. Products of two variables and quotients stay opaque, linked by congruence.
   Products are expanded only if that fails. `bv_kernel_div` also rewrites
   compiler "magic number" products back to divisions (`DivMagic.lean`).

`EvalRules.lean` opens the machine and source evaluators into plain bit-vector
terms. Use `open_eval [src, cert]` rather than unfolding `eval` with `simp`,
which leaves unreduced `Decidable` instances that `bv_normalize` cannot match.

`contracts/campaign6/Symbolic.lean` gained `slt`, `sra`, `mulh`, `mulhu`,
`mulhsu`, `div`, `divu`, `rem`, `remu`, `blt`, `bge` and their immediate forms.
Loads, stores, `auipc`, calls and compressed code are still rejected.

## What is counted

`contracts/campaign6-evaluation/evaluate.py` reports each stage separately.
They must not be added or averaged.

- **Translation** (`composition`): the linked RV32IM ELF returns the value of
  the project's scalar AST for all register inputs.
- **Property** (`property`): the ELF result equals the written contract in
  `diverse/specifications.py` for all register inputs.

Normalization of genuine compiler MIR, and translation from it, are measured in
`contracts/campaign8-mir`, not here.

Development split (80 programs), same ELF bytes as the first run. Full rows are
in `evidence/development.json`.

| Stage | First run | Now | Of |
|---|---:|---:|---:|
| Source totality | 47 | 80 | 80 |
| Machine certificate | 59 | 80 | 80 |
| Expression equivalence | 37 | 80 | 80 |
| **Translation**, composed theorem | 24 | 80 | 80 |
| Contract exported and compared with z3 | not run | 80 | 80 |
| **Property**, ELF meets written contract | not run | 80 | 80 |

What closed the 56 earlier misses: 21 needed the added instructions, the others
needed a kernel-only prover or shifts and conditions put in a form it can read.
The tactics were developed on these 80 programs. The held-out 20 were run once
with the frozen code: 20 of 20 in both counts, see
[the results page](../../docs/CAMPAIGN8.md) for what that does and does not show.

Known limits: a quotient by a *variable* is opaque apart from
`x % y = x - x / y * y`, so a range claim about it can fail. A goal that really
needs two different variable products expanded is tried for 8 seconds only.

## Trusted parts

- Lean's kernel, the ELF code selector and the RV32IM instruction semantics.
- The scalar parser and AST exporter (`r2r/front.py`, `source_term`).
- `export_spec.py`, which rewrites each z3 contract operator by operator as a
  Lean term. Lean's value is compared with z3's on 24 fixed inputs per program.
  That catches slips, it does not prove the exporter.
- CaDiCaL, `BvKernel.lean` and `DivMagic.lean`'s tactics are not trusted.

## Rerun

```sh
export LEAN=/path/to/lean-4.37.1/bin/lean RUSTUP_TOOLCHAIN=1.90.0
python contracts/campaign6-evaluation/evaluate.py OUT --split development --workers 2
```

`Controls.lean` holds positive and negative controls: false goals are refused,
a forged certificate evaluates to `false`, and the added instructions are
checked at their corner cases.
