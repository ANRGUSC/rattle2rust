# Rattle2Rust scalar contract correspondence

**18 December 2026** · Pinned Rattle `3237c1496bb7566637d2bacf51c67d8c984d4e56` · RV2Lean `23284259889952d916acdc9c5d4d93e00f4145b0`

For **14 of 14 functions**, the scalar precondition and postcondition of a Rattle header elaborated in isolation agree with the shared contract language. Both AnTT kernels checked the header projections and the native primitive laws. Lean proved that the shared equations determine the operations and connected the contracts to the same 28 RV32 images. The result covers typed scalar inputs and normal returns. The compiler's whole-crate resolution and body semantics remain open.

## What was checked

| Check | Result | Meaning |
|---|---:|---|
| Rattle grammar | 14/14 | The exact declaration bytes give the expected signature and clauses, and the body parses. |
| Formal primitives | 14/14 laws | AnTT proves the arithmetic, comparisons, Boolean operations, selections and Boolean faithfulness against a unary model. |
| Shared arithmetic | 6/6 laws | AnTT proves the recursions, Euclidean specification, zero-divisor rule and comparisons. Lean proves uniqueness and exhibits a model. |
| Clause equivalence | 28/28 in each model | Both directions hold for the original clauses versus native evaluation and versus unary evaluation. |
| Elaborated Rattle headers | 84/84 statements | For each header, two signature equalities, four predicate equivalences and two effect equalities are grouped into six statements. |
| AnTT replay | 179/179 | Both kernels accepted 14 grammar, 81 semantic and 84 header statements with no reported axioms. |
| Lean | 28/28 images | The domain and relation agree with the archived predicates. The modeled return satisfies the contract. The audit covers 261 declarations per target. |
| Negative controls | 7/7 rejected | Both systems rejected three formula changes. The Rattle host rejected four independent header changes. |
| Whole-crate verification | 0/14 | No equivalence to a whole-crate compiler export or simulation of Rattle MIR is claimed. |

Three functions have a written `requires` clause. The other eleven have the unrestricted typed domain. Eleven trivial domain propositions are included in the 28 equivalences. All fourteen postconditions are explicit. The result predicates apply to arbitrary candidate outputs of the given type, including outputs different from those returned by the implementation.

## The 14 contracts

The following table uses mathematical naturals with truncated subtraction, and Booleans. A dash means no extra scalar precondition. Argument and result widths are checked at the RV32 boundary.

| Function | Requires | Ensures | Crate default for this function |
|---|---|---|---|
| checks | x < 1000 | result = 3x + 8 | total |
| is_at_most | — | result is true iff a ≤ b | partial |
| is_at_least | — | result is true iff b ≤ a | partial |
| through_big_endian | — | result = n | partial |
| swap_halves | — | result = (n mod 65536) × 65536 + ⌊n / 65536⌋ | partial |
| through_memory_order | — | result = n | total |
| has_flag | 0 < flag | result is true iff ⌊flags / flag⌋ mod 2 = 1 | total |
| word_above | — | result = max(depth − 8, 0) | never panics |
| half_way | — | result = 4 if high and 0 otherwise, and result ≤ 4 | total |
| lower_row | — | result ≤ row | total |
| alike | — | result = q if p and ¬q otherwise | total |
| only_if | — | result ≤ weight | never panics |
| alone | — | result = flag | partial |
| latter | first is true | result = second | total |

Seven inherit `#![total]`. Two are handwritten functions in crates with `#![never_panics]` and `#![total(derives)]`. Five use partial correctness. These classifications come from pinned crate attributes. The Lean theorem `observedMode` specializes the obligation to an already modeled normal return. It provides no independent proof of the original crate's behavior on panic or divergence.

Five functions come from crates marked `#![targets("x86_64-linux")]` — word_above, half_way, lower_row, alike and only_if. Only their scalar contracts were studied. The upstream compiler targets x86-64 Linux. RV32IM and RV32IMC are the two backends tested here through Rust and RV2Lean. The contract language itself has no instruction set, word width or calling convention.

## How the proof works

1. **Source.** The frontend reads Git objects at the pin and compares each declaration against the frozen experiment. The AnTT theorem for each source runs Rattle's `Grammar.file` on its bytes and checks `Grammar.body`. By reduction the projection equals the expected function name, modifiers, parameter names in order, types, return type and clause bytes including braces. It requires a single declaration without local attributes, generics or where predicates. It discards visibility and the parsed body. The manifest records paths, file digests, root attributes and the prelude origins of the operators.
2. **Clauses.** The translator constructs a sorted formula with result slot 0 and arguments starting at 1. References are checked for scope and sort. A precondition cannot mention the result. AnTT reads the original clause text inside a standalone theorem under the pinned primitive imports. The theorem uses both directions of `reflects`, which proves for every formula that the Boolean evaluator accepts exactly when its logical interpretation holds. A wrong parse cannot pass simply by printing the same newly parsed formula on both sides.
3. **Primitive semantics.** [Primitives.antt](../contracts/antt/Primitives.antt) uses the pinned `native.Bridge` and `native.DivMod` theorems to connect native naturals to `std.Nat`. It proves the comparison laws by reflection and the Boolean laws by cases. The transport proofs proceed by induction over numbers, flags and formulas. `native_complete` covers every native environment and formula, using the encoding round trip. The laws include truncated subtraction, quotient zero and remainder equal to the dividend at divisor zero.
4. **Shared interpretation.** [Primitives.lean](../contracts/lean/Primitives.lean) derives the operations of `ScalarModel` from `Recurrences`. Addition, subtraction and multiplication are unique by induction. A positive divisor gives a unique quotient and bounded remainder by `Nat.div_mod_unique`. Boolean truth determines equality and order tests. `canonical` witnesses consistency, and `agrees` relates every formula to its logical meaning. The generator compares the six arithmetic statements, all 21 native equations and all 21 unary equations across languages after explicit notation and carrier conversions. These comparisons are syntactic checks.
5. **Elaboration.** [compiler.py](../frontends/rattle/compiler.py) extracts 14 function bodies verbatim from the pinned compiler's `proving/descriptions` sources, including `triple`, `by_marks` and the argument binders. It compiles them in a [restricted host](../frontends/rattle/driver.rs) with Rattle's unmodified `antt-facade`. Each row in [headers.tsv](../evidence/contracts/headers.tsv) supplies the parameter names, scalar types, mode and original clauses. The host constructs a `RattleGenerated.Source.Header` and elaborates the snippets under `RattleGenerated.Prelude`. The proof module imports these elaborated definitions as `Bindings`.
6. **Header projections.** [Elaborated.antt](../evidence/contracts/Elaborated.antt) applies `choose`, `function_of` and `callable_of` at logic level zero. For arbitrary context, regions, call and model arguments, `Requires` and `Ensures` are equivalent to unary formula acceptance. The proofs open and reconstruct the raised propositions. They also specialize the pair of predicates to a list of scalar words packed as nested pairs, decoding a Boolean by equality with 1. The signature theorem checks the ordered parameter and result types. The effect theorem compares `IsTotal` and `Allows … panic` with `Trivial` or `Never`. This checks the stated obligations only.
7. **Machine code.** The Lean generator reads the original domain and result goals from the archived certificates. It checks each ELF's digest, entry point and image bytes. `domainEquivalent` and `relationEquivalent` establish bidirectional agreement. `portableCorrect` uses the machine application theorem to obtain a return, a valid result bound and the postcondition. `modelDomain`, `modelRelation` and `modelCorrect` transport these results to any model satisfying the primitive laws. `unaryDomain`, `unaryRelation` and `unaryCorrect` specialize the proofs to any interpretation satisfying just the recurrences. Boolean ABI values are 0 or 1. Numeric words range from 0 through 2³² − 1. The RV2Lean entry convention uses a zero return address.

For example, `lower_row` promises only an upper bound on the result. Proving that the machine returns one particular value would leave open whether the translation silently strengthened that specification. The independent relation theorem compares the two predicates for **every** representable output. The negative controls hold the source text and old Lean predicates fixed and change only the portable tree. AnTT reports a type mismatch at the expected declaration. Lean fails at the expected equivalence in the RV32IM replay.

## Trust boundary

The formal native operations satisfy the laws within AnTT. AnTT's optimized Rust evaluation of closed literals remains trusted, as documented in the pinned [native extension contract](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/native-extensions.md). The semantic checks use native naturals. The grammar and host also enable character and string extensions. The two kernels share infrastructure. Lean allows only `propext`, `Quot.sound` and `Classical.choice`. Each proof assistant checks its own statements. Identification of constructors, variable slots and the comparison tooling remains external to the kernels.

The host supplies the scalar signature and inherited mode, with no receiver argument, generics, ghosts, asynchronous calls, additional bounds, IO specifications or inferred allowances. It bypasses crate-wide name resolution and type inference. These definitions are re-elaborated in the compiler's AnTT interface. The self-hosted Rattle compiler did not export them from the full crates. A future comparison must check those exports including the target context. A separate simulation must connect typed bodies and MIR to the Lean model, including exceptional outcomes, memory and effects.

The four host controls hold the formula proofs fixed and change one compiler input each. They tighten the bound on `checks`, swap parameters of `is_at_most`, change `alike` from total to partial and replace the Boolean argument of `lower_row` with a number. [elaboration.json](../evidence/contracts/elaboration.json) records the resulting type errors, input and driver digests, and full replay digest. The compact audit preserves statement and header hashes.

## Reproduce

Use a Linux checkout with Git, Python 3.11 or later, rustup, elan and a C toolchain installed. The setup builds both AnTT binaries and the pinned RV2Lean dependencies.

```sh
scripts/setup.sh --with-rattle
.venv/bin/python -m unittest discover -s tests
.venv/bin/python scripts/check_evidence.py
./rattle2rust contracts
```

For a memory-constrained host the optional wrapper limits rustc parallelism in the large elaborator crate. Use `RUSTC_WRAPPER="$PWD/scripts/rustc-antt.sh" scripts/setup.sh --with-rattle` in the setup step. The study used those flags plus compiler timing diagnostics. The compiler needs several GiB of available memory.

The last command writes to `build/contract-study`. Use `--stage emit`, `--stage antt`, `--stage elaborate` or `--stage lean` to isolate a phase. The elaboration phase runs the four header controls. The full run adds the three formula controls. AnTT runs without a cache and then exports to a fresh cache for `antt-core --kernel both`. No axioms are allowed. The manual CI workflow repeats these steps.

The archive in `evidence/contracts` contains `contracts.json`, the three AnTT sources, the input table, both Lean modules, `*.audit` dependency logs, per-checker JSON summaries and `controls.json`. The original images and proofs remain in `evidence/elf` and the paths listed in `evidence/index.json`. Rerun the checkers to verify the archived claims. Audit logs alone are not proof objects.
