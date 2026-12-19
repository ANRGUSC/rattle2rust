# Separate pilot of Anthropic’s Lean-to-AnTT translator

**Use the translator to bring Lean proofs into AnTT for independent checking.**
Both AnTT kernels accepted all 28 archived RV32IM reflection theorems for
the original 14 functions. A second experiment connected a small Lean proof
to the existing AnTT contract evaluator for `checks`. Neither experiment adds a
function to the frozen embedded benchmark.

## Results

| Experiment | Accepted | Items checked by each AnTT kernel | Axioms of the requested results |
| --- | ---: | ---: | --- |
| Archived Lean domain and relation reflection | 28/28 targets, 254/254 translated declarations | 4,758 | Excluded middle on all 28 |
| Two new Lean arithmetic proofs | 2/2 targets, 17/17 translated declarations | 4,371 | Excluded middle for rewriting, none for reduction |
| Handwritten AnTT bridge | 6/6 declarations | 4,509 | None for the final contract theorem |

The totals include overlapping dependencies and must be read separately.
Every run uses the `new` and `proved` kernels. A negative control changed
only the conclusion of `by_reduction` from `x * 3 + 8`
to `x * 3 + 9`. AnTT rejected the proof with `TypeMismatch` at that declaration.

### Archived contracts

The script compiles [rv32im.lean](../evidence/contracts/rv32im.lean) unchanged
and exports each function's `*_domain_reflects` and `*_relation_reflects`.
Each theorem relates the Boolean evaluator of a generated formula to its
propositional meaning. These targets share a general reflection lemma.
The 28 results establish that the translated proofs typecheck. Their evaluator
and formula types come from the translator. Identifying these with the
independently written AnTT evaluator and the original Rattle contracts remains
a separate proof obligation. This run excludes RV32IMC, machine execution,
the `satisfies` theorems and Rust code generation.

### Native contract bridge

[Pilot.lean](Pilot.lean) compares repeated addition against the `checks`
postcondition. One proof rewrites multiplication. The other starts the sum at
zero so Lean can prove the equality by definitional reduction. The translator
uses native naturals but gives addition and multiplication their own definitions.
[Bridge.antt](Bridge.antt) applies the translator's `Nat-add_native` and
`Nat-mul_native` lemmas, commutativity and zero addition to derive the same
native statement by both routes, with matching AnTT statement hashes.

For every natural `x`, `pilot.contract_checks` then uses the reduction proof and
[`ContractStudy.checks_relation_unary`](../evidence/contracts/src/Lib.antt)
to show the unary evaluator accepts `x + x + x + 8` as the result. This covers
the specified domain `x < 1000` at the level of natural arithmetic. The example
is a mathematical implementation of the postcondition. It makes no assertion
about overflow, extracted instruction sequences or correspondence of the
source languages in general.

## Trust and recommended use

Lean reports `propext` and `Quot.sound` on each archived target and no axioms
on the two new proofs. The upstream checker permits `Prim.Axiom.ac`,
`Prim.Axiom.lem` and `ml.Base.Choice.eps` across its library. The table reports
the actual transitive dependencies of the selected results from `antt-core`.
The native natural-number extension is enabled throughout. For example, the
final contract theorem depends on 1,411 other items, of which 143 took answers
from native code, even though its axiom list is empty.

Use a theorem-specific axiom check and compare statements before accepting
translated proofs. The two arithmetic proofs show why proof style matters.
The next step is to prove that the translated evaluator and the existing
AnTT evaluator agree on the shared formula constructors. That would let
the reflective proofs contribute to broader correspondence. The translator
itself has no verified semantic preservation guarantee in this experiment.

## Reproduce

With the repository prerequisites, Lean 4.35.0 and the pinned Rust nightly
installed, run from the Rattle2Rust root.

```sh
bash scripts/setup.sh --with-rattle
(cd ../rv2lean && lake build RV2Lean.Rules)
bash pilot/run.sh
```

The first two commands can be skipped for prepared checkouts. The pilot uses
the revisions in [pins.env](../pins.env), Rattle's
`antt/mathlib/tools/translate` and `tools/check.py`. Custom checkout paths
can be supplied as absolute `RATTLE_DIR` and `RV2LEAN_DIR`. Use
`CARGO_NET_OFFLINE=true` when dependencies are already cached.

Each run prints its private `build/lean-antt.*` directory. Inspect
`tree/src/Pilot.antt`, `bridge.log`, `negative.log`,
`archive/tree/src/rv32im.antt`, `archive/translation.log` and the
`statements/` directories. [audit.py](audit.py) checks the pinned arithmetic
and bridge statement hashes and dependencies. The runner checks all 28
archive names and axiom reports separately. Changes to these baselines need
review before updating the checks.
