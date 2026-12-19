# Separate pilot of Anthropic’s Lean-to-AnTT translator

**Both AnTT kernels verified contract correspondence for the 14 original
functions on RV32IM and RV32IMC.** For each architecture the checker proved
28 equivalences between elaborated Rattle preconditions or postconditions
and translated Lean predicates. The proof quantifies over the scalar values,
call, regions and type context. It depends on excluded middle. A formal proof
that translation preserves arbitrary Lean meanings remains open.

## Results

| Check | RV32IM | RV32IMC | Axioms of the selected AnTT results |
| --- | ---: | ---: | --- |
| Archived Lean reflection theorems | 28/28 | 28/28 | Excluded middle |
| Translated declarations including dependencies | 254/254 | 254/254 | Inspected per target |
| Generic evaluator lemmas | 5/5 | 5/5 | Excluded middle |
| Formula tree identities | 28/28 | 28/28 | None |
| Elaborated `Requires` equivalences | 14/14 | 14/14 | Excluded middle |
| Elaborated `Ensures` equivalences | 14/14 | 14/14 | Excluded middle |

For each architecture the `new` and `proved` kernels each checked 4,758 items
in the translation and 17,026 items in the combined Rattle and translated
project. These counts overlap. Both targets use the same 14 source contracts.
This pilot adds no functions to the frozen embedded benchmark.

## How the proof works

1. The runner compiles [rv32im.lean](../evidence/contracts/rv32im.lean) and
   [rv32imc.lean](../evidence/contracts/rv32imc.lean) unchanged. It translates
   each `*_domain_reflects` and `*_relation_reflects` theorem with its dependencies.
   Each relates an executable Boolean test to the proposition it represents.
2. [Evaluator.antt](Evaluator.antt) maps all 8 numeric, 6 Boolean and 7 formula
   constructors into the translated Lean types. Structural induction proves
   agreement for every formula and environment, including division and remainder
   with a variable or zero divisor. The `semantics` theorem composes the two
   reflection proofs to identify the propositions in both directions.
3. [correspondence.py](correspondence.py) regenerates headers and projected
   proofs from the pinned Rattle sources and checks the archived copies match.
   It extends the project's scalar compiler host with a client module, leaving
   the existing header builders and projection proofs unchanged. For each
   formula, `refl` checks that its encoded tree is the translated Lean tree.
4. The generated client combines the compiler's packed model equivalence,
   native-to-unary evaluator agreement, the structural proof and the translated
   reflection theorem. The final conclusions mention the actual `stated` fields
   and translated Lean predicates. For example the theorem for `checks` proves

   ```antt
   (C.checks_stated ctx regions).Ensures call (pair (scalar x) nil) (scalar v)
     ↔ T.Checks_relation v x
   ```

   Rattle models use packed scalar naturals. A Boolean slot is decoded as true
   exactly when its scalar equals one. Argument order and the separate return
   slot are checked by the types. The runner rejects any missing theorem or
   changed [statement hash](statements.json). Negative controls substitute a
   different domain tree and swap the arguments of `is_at_most`.

## Arithmetic proof experiment

[Pilot.lean](Pilot.lean) compares repeated addition against the `checks`
postcondition. One proof rewrites multiplication. The other starts the sum at
zero so Lean can prove the equality by reduction. [Bridge.antt](Bridge.antt)
derives the same native statement by both routes, with matching statement
hashes. Both kernels accepted 17/17 translated declarations (4,371 items)
and 6/6 bridge declarations (4,509 items). The rewrite proof introduces
excluded middle in translation. The reduction proof and its final
`pilot.contract_checks` theorem have no axiom dependencies. The checker rejects
an altered conclusion with `x * 3 + 9` in place of `x * 3 + 8`.

## Trust boundary

Lean reports `propext` and `Quot.sound` for the archived reflection targets and
no axioms for the two arithmetic proofs. The upstream translation library
permits `Prim.Axiom.ac`, `Prim.Axiom.lem` and `ml.Base.Choice.eps`. The combined
host permits excluded middle in its client. Kernel replay reads the full
library cache, then checks the actual axiom dependencies of each selected
theorem. Native natural, character and string computations are trusted by
the combined check. The same compiler host and source extraction assumptions
as the original scalar study apply.

The checked equivalences are internal AnTT theorems about the translator's
output. The mapping from original Lean declarations to those translated types
and the source-to-header step still require trust. These equivalences concern
preconditions and postconditions on packed scalar models. They do not
establish termination, effect correspondence, Rust source correctness or
end-to-end machine verification.

## Replay

Use Lean 4.35.0, the pinned Rust nightly and the repository prerequisites.
Run from the Rattle2Rust root.

```sh
bash scripts/setup.sh --with-rattle
source .venv/bin/activate
(cd ../rv2lean && lake build RV2Lean.Rules)
bash pilot/run.sh
```

Prepared checkouts can run the last command directly with the Python
dependencies available. The runner uses [pins.env](../pins.env) and
Rattle's `antt/mathlib/tools/translate` and `tools/check.py`. Set absolute
`RATTLE_DIR` or `RV2LEAN_DIR` for custom checkouts. Use
`CARGO_NET_OFFLINE=true` when dependencies are already cached.

Each run prints its private `build/lean-antt.*` directory. Under each target
look for `translation.log`, `tree/src/<target>.antt`,
`correspondence/Bridge.antt`, `correspondence/kernel.log`, the rejected
controls and the statement hashes. The arithmetic audit uses [audit.py](audit.py).

## Separate experiment on all 100 frozen ports

Both kernels accepted **200 RV2Lean machine correspondence theorems**,
one per image on RV32IM and RV32IMC. Each says that, for any stop address,
fuel and initial state, executing the reference machine on the certified
image agrees with the lifted instruction plan. These results cover the
machine-to-plan step. The port's application contract still uses the
benchmark's Z3 checks. The original 14 scalar predicate equivalences and
the 200 machine theorems measure different properties.

| Group | Images accepted | Declarations checked | Items per kernel |
| --- | ---: | ---: | ---: |
| Original archived proofs | 194 | 3,252 | 8,344 |
| Packet-by-packet decoder proofs | 6 | 1,926 | 6,635 |

The first attempt to check every proof in one module received SIGKILL.
The six largest decoder proofs belonged to `pid`, `checksum` and `sample`
on both architectures. [split_decoder.py](split_decoder.py) replaces the
single `decide +kernel` over each entire instruction list with 116 individual
packet lemmas in total. It proves upper-immediate instructions by reduction
and uses kernel decision procedures for the other instructions. List
composition proves the original validation condition. The archived image
bytes, plans, `checked` statements and `correspondence` declarations are
preserved. The source archive remains unchanged.

Run this optional gate with the directory printed by `pilot/run.sh`.

```sh
bash pilot/images.sh build/lean-antt.XXXXXXXX
```

The runner reads [certificates.zip](../diverse/certificates.zip) and checks
the exact target set against [benchmark.tsv](../diverse/benchmark.tsv).
Each group uses a separate module search path. [image_audit.py](image_audit.py)
requires a unique translated theorem for each target, both kernel verdicts,
the expected axiom dependencies and a pinned digest of the per-target statement
hashes. Each checked theorem uses excluded middle in AnTT. Lean reports
`propext` and `Quot.sound`. The output includes the full original Lean input
and the six recomposed proofs under `packets/App.lean`, along with the
two `image-statements.json` manifests and kernel summaries.
