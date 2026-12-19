# Rattle2Rust scalar contract correspondence

**18 December 2026** · Pinned Rattle `3237c1496bb7566637d2bacf51c67d8c984d4e56` · RV2Lean `23284259889952d916acdc9c5d4d93e00f4145b0`

All 14 upstream functions with previously verified explicit postconditions now have proofs on both sides of a shared contract language. The result concerns scalar input domains and normal returns. It depends on interpreting the same primitive operations and variable bindings consistently across the two proof assistants. Full Rattle verification remains open. The experiment keeps both the function set and the 28 RV32 executables fixed.

## What was checked

| Check | Result | Meaning |
|---|---:|---|
| Rattle grammar in AnTT | 14/14 | The exact declaration bytes parse to the expected signature and clause list. The body parser succeeds. |
| Domain and relation in AnTT | 28/28 | The original clause propositions are equivalent in both directions to acceptance of their corresponding formula trees. |
| AnTT kernel replay | 43/43 | Both kernels accept 14 extraction statements, 28 equivalences and one general reflection theorem, with no allowed axioms. |
| Lean on RV32IM and RV32IMC | 28/28 images | The portable domain and relation agree with the archived Lean predicates. The modeled return satisfies the portable contract. |
| Deliberate mismatches | 3/3 rejected by each system | One changed limit, one reversed comparison and one lost negation. |
| Full Rattle elaboration and program semantics | 0/14 | The proofs do not transfer the complete source program's safety, termination or effect guarantees. |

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
3. **Shared meaning.** Each checker receives identical constructor terms. The driver checks all 21 executable equations for the same patterns and right-hand sides after removing equation syntax. Lean proves `ScalarModel.transport` by structural induction for any representation preserving numeral and Boolean values, arithmetic, comparison, selection and Boolean operations, with a faithful Boolean encoding. `ScalarModel.standard` witnesses the laws. The theorem assumes only primitive laws. There is no hypothesis granting correctness of a translated formula.
4. **Machine code.** The Lean generator reads the original domain and result goals from the archived certificates. It checks each ELF's digest, entry point and image bytes. `domainEquivalent` and `relationEquivalent` establish bidirectional agreement. `portableCorrect` uses the machine application theorem to obtain a return, a valid result bound and the postcondition. `modelDomain`, `modelRelation` and `modelCorrect` transport these results to any model satisfying the primitive laws. Boolean ABI values are 0 or 1. Numeric words range from 0 through 2³² − 1. The RV2Lean entry convention uses a zero return address.

For example, `lower_row` promises only an upper bound on the result. Proving that the machine returns one particular value would leave open whether the translation silently strengthened that specification. The independent relation theorem compares the two predicates for **every** representable output. The negative controls hold the source text and old Lean predicates fixed and change only the portable tree. AnTT reports a type mismatch at the expected declaration. Lean fails at the expected equivalence in the RV32IM replay.

## Trust boundary

The two proof assistants verify separate statements. The bridge trusts the interpretation of AnTT's primitive operations as an instance of the stated laws, the assignment of source names to slots, and the generation and comparison of the files. There is no formal embedding of either kernel into the other. AnTT uses its native natural-number extension and the reference grammar also enables character and string extensions. The two AnTT kernel implementations share infrastructure. Lean dependencies are restricted to `propext`, `Quot.sound` and `Classical.choice`.

The source theorem covers isolated declarations. Standalone clause elaboration does not establish the full compiler's resolution of every name, inferred specification, call precondition, or target-dependent operation. The next step is to obtain the compiler's elaborated contract objects and show that their relevant projections equal the checked terms. A separate simulation must connect the typed body and MIR to the Lean implementation model, including exceptional outcomes, memory and effects. Board execution and full firmware are outside this result.

## Reproduce

Use a Linux checkout with Git, Python 3.11 or later, rustup, elan and a C toolchain installed. The setup builds both AnTT binaries and the pinned RV2Lean dependencies.

```sh
scripts/setup.sh --with-rattle
.venv/bin/python -m unittest discover -s tests
.venv/bin/python scripts/check_evidence.py
./rattle2rust contracts
```

For a memory-constrained host the optional wrapper limits rustc parallelism in the large elaborator crate. Use `RUSTC_WRAPPER="$PWD/scripts/rustc-antt.sh" scripts/setup.sh --with-rattle` in the setup step. The study used those flags plus compiler timing diagnostics. The compiler needs several GiB of available memory.

The last command writes to `build/contract-study`. Use `--stage emit`, `--stage antt` or `--stage lean` to isolate a phase. Only the full run includes the negative controls. AnTT runs without a cache and then exports to a fresh cache for `antt-core --kernel both`. No axioms are allowed. The manual CI workflow repeats these steps.

The archive in `evidence/contracts` contains `contracts.json`, the two AnTT sources, both Lean modules, `*.audit` dependency logs, per-checker JSON summaries and `controls.json`. The original images and proofs remain in `evidence/elf` and the paths listed in `evidence/index.json`. Rerun the checkers to verify the archived claims. Audit logs alone are not proof objects.
