# What a successful run means

The driver operates on UTF-8 source. The fragment parser reads declarations, attributes, arguments, return types, named preconditions and postconditions, bindings and expressions. The IR stores source text, clause tokens, labels and attributes. Bindings become typed, immutable expression trees. A sequence retains definedness checks for dead expressions. Calls to earlier functions without clauses are expanded. Contracted callees are refused because substitution alone cannot justify their preconditions.

The renderer generates a prefixed, C-ABI, no_std Rust function. Its callers must establish the declared preconditions. They are preserved in the source comments, IR and proof interface. The generated code does not validate callers. For a source with restricted inputs, running the generated program outside that domain has no specified meaning here.

## Three paths through the artifact

1. The concrete Python evaluator computes reference results. The test set includes a solver witness, edges, and seeded random inputs filtered by the preconditions. The symbols in each linked ELF run under Unicorn. The QEMU user-mode harness copies the linked text to its exact address, compares the bytes before launch and checks all results via a Linux exit code. The harness only applies to self-contained pure functions.
2. The Z3 encoding uses 32-bit words for execution, explicit short-circuit and branch guards, overflow and shift checks, nonzero division checks and widened arithmetic for a very small natural-number clause grammar. Clause literals are bounded by 2³². The supported arithmetic terms fit in a nonnegative signed 66-bit word. The solver must find a witness and exclude every invalid execution, failed postcondition and model-candidate discrepancy. An unknown answer fails the translation. The solver is outside the Lean kernel.
3. RV2Lean reads a single RX segment and decodes its bytes. A generated Lean module proves whole-state correspondence and, when available, a total scalar return theorem. The independent source expression generator reads the frontend tree, never the recovered scalar. A bridge proves equality over all representable source inputs satisfying all assumptions. It applies the scalar theorem to prove the return, model frame and absence of RAM or event changes. If present, the postcondition is another theorem. The bridge attempts a concrete inhabitant for restricted domains. No source proof is credited for the state or scalar levels alone.

The three translation paths share the fragment parser. For the frozen cohort, the [contract study](Rattle2Rust-Contracts.md) additionally uses the pinned grammar and Rattle’s AnTT interface. A restricted host applies the compiler’s clause builders to scalar signatures. AnTT checks the resulting headers, including argument binding, candidate results and stated obligations. A body parse establishes syntax only. Whole-crate resolution and MIR remain outside the bridge.

## Machine boundary

Rust 1.90.0 produces relocatable objects at size optimization with overflow checks enabled and aborting panics. The bundled rust-lld links one entry per image. RV32IM uses address 0x80010000. RV32IMC uses 0x42010000 in the ESP32-C3 instruction window. No runtime, device image, peripherals, interrupts, flash mapping or bootloader are certified. A link failure such as an unresolved panic routine counts as a failure. The ELF reader rejects unsupported layouts.

The RV2Lean entry convention uses registers a0 through a2 and ra = 0 as a distinguished continuation. The seed state supplies other registers, memory and prior events. The proof uses the model's frame and machine semantics. It is conditional on loading the indicated bytes at the indicated addresses in that model. The QEMU runs use a real return address and independently test the calling convention. They are distinct evidence from the zero-continuation theorem.

Each proof file carries the ELF digest and literal image. Successful Lean runs are audited with #print axioms. The checker allows only the standard Lean dependencies propext, Classical.choice and Quot.sound. A candidate with an unresolved goal, forbidden placeholder, unapproved dependency or nonzero exit earns no credit at that level. Inspect the checked modules and .audit files. The untrusted generators and the report collector can misstate what an artifact means. Compare the literals with the linked ELF and inspect theorem statements. Assumptions include the interpretation of the Rattle fragment, the translation of clauses, the model of a RISC-V machine, image loading, the ABI and the Lean kernel. Neither the compiler nor model output serves as proof of the application statement.

## Proof interoperability

| Route | Evidence and remaining obligation |
|---|---|
| Shared specification | Both AnTT kernels check native-to-unary transport and 14 re-elaborated headers. Lean proves arithmetic uniqueness and checks 28 images. Cross-system interpretation of constructors and slots, the restricted host and the native runtime remain trusted. |
| Rattle MIR simulation | Open. A useful next step is to check a correspondence certificate between Rattle's typed bodies, lowered MIR and each IR node. This must address drops, failure, control flow and the original call domain. |
| Lean to AnTT | Anthropic's translation infrastructure goes in the opposite direction to importing arbitrary AnTT contracts. Checking translated Lean lemmas inside AnTT would still require a theorem there relating the two specifications. No such result is counted. |
| Reusable lemmas | Implemented for masks, comparisons and word operations. The scalar proof generator uses these alongside simplification and arithmetic tactics. Unsupported proof shapes remain visible. |

## LLM-assisted rules

The model supplies one string in a JSON object with exactly one key, expression. The expression parser restricts names, operations, result types and argument bindings. No model-provided Rust files, dependencies, build scripts, proof terms or new preconditions are accepted. The API backend sends source and diagnostic context only when explicitly selected. Do not submit private source to an unapproved service. Local GGUF and replay runs require no API token.

The local experiment uses grammar-constrained generation, greedy decoding and a maximum of 96 generated tokens per response. Replay keys bind a response to the full prompt. The budgets are one proposal for A or C and up to three rounds for D or E. B uses no model. Failures can feed back a parser error, compiler diagnostic, mismatch, symbolic counterexample category or failed proof level. Each repair goes through every check again. The E arm requires an application theorem. Its acceptance criterion is stricter than A–D. The CLI retains the frozen midpoint gap in assist to replay the study. Ordinary translate and build include the promoted rule.

## Sources and pins

- [Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) including the guide, operator grammar, reference frontend, scalar tests and standard library.
- [RV2Lean](https://github.com/ANRGUSC/rv2lean/tree/23284259889952d916acdc9c5d4d93e00f4145b0) including its machine, compressed decoder, scalar and application proofs.
- [Coleman et al., 2024](https://arxiv.org/abs/2405.08997) motivates a constrained intermediate language and rule-driven rendering.
- [Coleman et al., 2026](https://aclanthology.org/2026.loresmt-1.4/) motivates comparing component designs under a common task.
- [Coleman and Krishnamachari, 2026](https://aclanthology.org/2026.emnlp-main.1832/) motivates interchangeable local and remote models and ablation of individual model positions.

This adaptation replaces approximate semantic similarity with executable counterexamples and machine-level proof obligations. A correct approximation on most inputs still fails a universal claim.
