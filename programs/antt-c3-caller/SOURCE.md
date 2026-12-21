# From the upstream subtraction proof to the two call sites

The source of the arithmetic proof is [`std.Nat.sub-le`](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/lib/src/Nat.antt#L598-L600). It constructs a witness of `n - m ≤ n` by recursion on the subtrahend. Setting `m` to the high-lane bit gives both behaviors of the compiled selector. At zero, the original proof uses `std.Nat.le_refl`. At one, it combines the recursive result with the predecessor bound.

[contract_replay.py](contract_replay.py) binds two independently identified inputs.

* The Rattle file supplies the isolated postcondition `result ≤ row`. The generated module `OriginalBound.antt` states that relation over the upstream standard-library naturals. It contains no newly written proof.
* The pinned AnTT standard library supplies the original recursive proof and its dependencies. The replayer checks the arithmetic source digest, runs both AnTT kernels and exports the declarations. It requires original names throughout the dependency closure with Lean proof synthesis disabled. The digest inventory of all 17 upstream declarations is pinned independently of the exporter session. The closure includes identity, the natural-number datatype, the indexed order family, three eliminators and five point computations. The export can contain unrelated assumptions outside this closure. The Lean audit rejects an interpreted name, a failed declaration or an axiom dependency in this closure.

The resulting order is a family of types. [Join.lean](Join.lean) proves that inhabitation of the translated relation is equivalent to unsigned comparison, that the two natural-number representations are inverse under conversion, and that translated subtraction is saturating subtraction on ordinary naturals. The bound uses the actual translated witness. A Lean check inspects elaborated proof bodies for references to the witness and the machine execution theorems. This extra check distinguishes invoking the imported proof from merely producing an equivalent proposition.

## Machine consequences

The proof applies to every register state and stable word memory in the [two linked windows](EDGES.md) that reaches the `is_pair` entry. Both selected indices satisfy the source postcondition relative to their input rows. The ordinary call also establishes the capacity bound from its own instructions. For the tail-call suffix, the index is below 2²¹ exactly when the entry `s0` is below 2²¹ or it equals 2²¹ with a nonzero `s1`. This last case accounts for the one-step decrement. The longer `exported_guarded` proof starts at the earlier capacity check. Its conclusion includes the bound without an entry-row premise, assuming normal ABI returns from `words_below` and `was_loaded_alone` as modeled in [Guard.lean](Guard.lean).

The standalone helper and narrow guarded caller are checked independently against the same relation. One negative control exhibits equality on a real input, which rules out replacing the input contract by a strict decrease. Another generates `Detached.lean` with a correct independent Lean proof of the same bound. All 17 theorem axiom checks still pass. The only permitted error is the missing proof reference to `std.Nat.sub-le`, recorded in `detached.audit`.

## Replaying the checks

Run the full [pilot](README.md) with the pinned AnTT2Lean checkout. Inspect `antt-replay.json` in the fresh output directory for source and artifact hashes, the dependency inventory, translation rows and kernel axiom reports. The independent source and machine proof files are `Exported.lean`, `Caller.lean`, `Edges.lean`, `Guard.lean` and `Join.lean`.

This result connects a library proof to a separately extracted Rattle clause. It does not recover a whole-crate compiler proof object or transport through the univalence argument used in `native.Nat`. The bridge uses the underlying standard-library proof directly. Interpreting the original Rattle clause, extracting the executable windows and specifying RV32 instruction semantics remain separate modeling choices.
