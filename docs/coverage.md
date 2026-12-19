# Language coverage and obligations

The accepted input is a list of scalar function declarations. The parser recognizes a conservative fragment, plus a few library idioms. It implements its own typing rules and does not resolve modules, import user implementations or certify that a new source file passes the upstream compiler. Use standard built-in operations with their ordinary meanings. Generated inputs exercise the fragment grammar and have not all passed upstream elaboration.

| Area | Status | Rule or remaining obligation |
|---|---|---|
| Pure functions | Mechanical | Up to three `u32` or `bool` arguments and one scalar return. Recognizes `pub`, `const`, `#[inline]`, `#[inline(always)]` and `#[total]`. Source attributes remain in IR. Runtime translation does not export a const-evaluation interface or assert totality on the strength of an attribute. |
| Logic and comparison | Mechanical | Branches, Boolean connectives with short circuit, bitwise operations, comparisons, selected ordering queries and constant match arms with a mandatory fallback. No exhaustive enum analysis. |
| Ordinary arithmetic | Proof obligation | Reject any reachable overflow, underflow, zero divisor or out-of-range shift. Rust wrapping operations or explicit guards are permitted after proving source definedness on its domain. Outside the domain the output is unspecified. |
| Modular arithmetic | Mechanical | Addition, subtraction, multiplication, shifts, rotation, saturating addition and subtraction, minimum, maximum, absolute difference and midpoint for u32. No signed, floating or narrowing casts. |
| Dependent types and refinements | Partial proof obligation | Store clause text and names. Validate a small natural-number grammar, Boolean equalities, selected conditional terms and conjunctions. Require satisfiable input assumptions. Dependent type checking, quantifiers and arbitrary predicates remain unsupported. |
| AnTT and ghost code | Partial proof obligation | The [14-function study](Rattle2Rust-Contracts.md) checks scalar preconditions and postconditions of isolated headers elaborated with Rattle’s AnTT interface. Refuse unknown executable annotations and unsupported clauses during translation. Ghost bodies, opaque specification imports and whole-crate context remain open. |
| Arrays and loops | Partial mechanical | Local nonempty word arrays, literal or unrolled indices, literal-count for loops up to 32 and counted while loops with a final unit increment and upper bound at most 32. Reject out-of-bounds indices, arbitrary iteration, array parameters, array comparisons and dynamic slices. |
| Structs, enums and data structures | Unsupported in general | Tuple destructuring, constant match and checked arithmetic followed immediately by unwrap are special forms. No layout, discriminant or heap model. |
| Calls and mutable state | Partial mechanical | Local assignment, scalar immutable bindings and expansion of earlier uncontracted functions. Preserve definedness obligations even for unused values. Refuse recursion, contracted callees, external state and effects. |
| Ownership, borrowing and lifetimes | Unsupported in general | Scalar copies and one immediate borrowed comparison idiom only. No escaped references, mutable aliases or lifetime inference. |
| Traits, named implementations and generics | Unsupported | Needs elaborated implementation identity and concrete instantiation. A familiar method name alone cannot prove dispatch equivalence. |
| Destructors and resources | Unsupported | No allocation, drops, unwinding, resource ownership or deferred side effects. |
| Errors and panic | Proof obligation | Only defined successful paths of the supported operations. Checked unwrap requires proof of success. No recovery, propagation, panic-message or unwind equivalence. |
| Unsafe, pointers and memory | Unsupported | No arbitrary unsafe blocks, pointer arithmetic, raw memory, layout casts, MMIO or pointer-sized source integers. Machine frame for scalar proofs comes from RV2Lean. |
| Library and endianness | Partial mechanical | Whitelisted operations and matched byte-order round trips. No broad equivalence between Rattle and Rust libraries. |
| Concurrency and atomics | Unsupported | No interrupts, scheduling, weak memory or ordering model. |
| Missing scalar rules | Model proposal plus obligations | The controlled pilot withholds midpoint. Proposals must use the existing typed expression language, pass symbolic equality and testing, and in arm E close a Lean application theorem. Default translation now includes midpoint. No currently accepted source feature needs a live model. |
| Embedded execution | Partial mechanical | Freestanding RV32IM and RV32IMC leaf functions, static C caller and QEMU user-mode harness. Platform initialization, devices, interrupt safety and board-level timing remain open. |

## Phase status

A covers the scalar subset. B includes small loops, arrays, constant matching and bindings. C includes local mutation and selected calls. D remains largely open. E produces allocation-free objects and links individual functions. F includes a tested C caller and an untested ESP-IDF board project. The phases overlap because a pure scalar kernel can run on an embedded target before general borrowing or aggregate types are available.

## What to tackle next

1. Export elaborated bodies, resolved library operations, contracts and source spans from the upstream frontend. Pair every fragment with a runnable x86 reference and differential outcomes, including expected failures.
2. Prove that the same typed declarations map to Lean with equivalent input predicates and specification denotations. Treat agreement of preconditions in both directions as a theorem. Preserve proof identity and stage invariants through MIR.
3. Extend aggregate and memory support only with layout, ownership, bounds, aliasing and frame obligations. Use invariant proofs for unbounded loops and modular precondition checks for calls.
4. Repeat the comparison on independently curated projects, with larger models, matched budgets and confidence intervals clustered by family. Test the final relocated ELF on an actual ESP32-C3 and measure cycles and memory.
