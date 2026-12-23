# Executable upstream Rattle MIR (Campaign 6)

This is a deliberately small, fail-closed entry into the compiler's real
MIR, independent of the Rattle2Rust source parser. Two complete packed
`.rtb` fixtures are checked in as hex to make offline replays possible:
not synthetic ASTs and not Rust MIR dumps.

| Source & selected item | Width | What the Lean theorem says for all inputs |
|---|---:|---|
| `increment.rt` / `rattle_preview::increment` | 8 | Returns `some (x+1)` for x<255; faults at 255 |
| `scalar.rt` / `rattle_preview::choose` | 32 | Returns `some (x XOR y)` if unsigned x<y, else `some y` |

The former originates in the successful [Rattlec MIR analysis run](https://github.com/ANRGUSC/rattlec/actions/runs/51295124889)
(artifact `17647320370`), and was reproduced byte-for-byte. The latter was
emitted by the exact same upstream compiler, and its repeat compile was
byte-identical. Full artifact and exact source digests, the compiler pin,
the pinned decoder revision and selected function IDs are in
[`fixtures/provenance.json`](fixtures/provenance.json). The CI job
re-emits both artifacts from checked source bytes on every run: it does
not certify a manually maintained expected Lean body.

## Reusable theorem

`Mir.lean` defines dependently typed word and Boolean expressions, mutable
local-slot execution and a symbolic normalization to expressions referring
only to the immutable initial environment. Strict add, subtract and multiply
are partial (checked for overflow); wrapping arithmetic and bitwise operations
are fixed-width; comparisons and conditionals are unsigned. A typed local
read is partial if it is uninitialized. The symbolic term has explicit
`force` nodes: even a dead, overwritten assignment can fault and must not
be silently dropped. `compile_correct` and `compile_inputs_correct` prove
semantic equality for **every** input environment and **every** well-typed
AST in this finite, loop-free language, including faults and branches.
They are structural induction proofs, not enumeration or fuzzing.

`Structured.lean` independently implements nested MIR sequences, conditional
arms, block scopes, `Exit` depth and return as an executable structured
semantics with explicit continuation outcomes. `Stmt.lower_correct` proves
the CPS flattening correct for every structured statement, initial environment,
arbitrary continuation and arbitrary exit continuations. `Stmt.flatten_correct`
and `Stmt.normalize_correct` compose the lowering with the symbolic
normalization, including faults. Each generated Lean module contains both
the original nested statement tree and the adapter's flattened body; the
kernel checks `flatten_agrees` by reduction, so a bug in this flattening
cannot silently change either fixture's statement semantics.

`extract.py` decodes the exact upstream bodies wire format via pinned
Rattlec, selects a unique function body by name, checks all accessed
local types, operation kinds, word width, arities, constant ranges, entry
kind and assignment/return types. It lowers the supported structured
statements into the typed AST. It rejects unsupported operations instead
of falling back to source syntax or pretending calls are pure. In particular
the same actual scalar fixture contains a wrapping addition method call
which is **rejected**, because a library call needs a separate semantics.
Unused non-scalar locals are allowed; accesses to them are rejected.

The adapter accepts scalar `Assign`, `Return`, `Cond`, `Block` and `Exit`,
with unsigned 8/16/32-bit scalar values, no mixed widths or Boolean arguments,
and Boolean comparison temporaries; it disallows calls, loads/stores,
storage regions, generic/witness operations, loops, concurrency and foreign
operations. There is no claim of coverage of full Rattle MIR or of all
accepted Rattle source. Strict arithmetic rules correspond to the pinned
upstream interpreter's `compiler/interpreter/src/language/operators.rt`;
this correspondence has been inspected but not mechanically proved.

## Replay

Requires Python 3.11+; Lean 4.37.1; a clean checkout of
`ANRGUSC/rattlec` commit `ef9a3c67d6da5f73517715df1ac9d60f8fe9db5c`.
Use a fresh output directory:

```sh
export PYTHONPATH=/path/to/rattlec
python3 frontends/campaign6-mir/replay.py /tmp/campaign6-mir --lean /path/to/lean
```

For **live binding** add `--rattle-root /path/to/anthropics/rattle/rattle`.
The checkout and compiler executable must exactly match the pin and
SHA-256 in the provenance file. The script uses the upstream CLI to
build dependency interfaces (the bootstrap `source_step` procedure;
no proof build), then uses Rattlec's `bodies` stage and compares the
fresh output against the recorded bytes. This writes interface artifacts
under `bazel-bin/library` in the supplied Rattle checkout; use a fresh
checkout for live runs. CI uses the pinned setup-rattle action.

Each replay emits `Mir.lean`, `Structured.lean`, `Increment.lean`, `Choose.lean`, associated
manifests with source/body hashes and MIR node data, a report, and Lean
audit. For downstream proofs import `Choose` or `Increment`: the generated
namespaces are `Campaign6.Mir.FixtureChoose` and
`Campaign6.Mir.FixtureIncrement`. `structured_normalized` composes the generic structured semantics through
normalization, `normalized` is the mutable-local simulation theorem,
and `exact` is an independently stated all-input result
law. Kernel axiom audit permits the ordinary Lean axioms and disallows
`sorryAx`. The negative controls cover source mismatch, a changed wire
checksum, actual unsupported calls, invalid local destination, mutation of
XOR to OR (the universal law must fail), strict dead assignment overflow,
uninitialized local read, a raw-tree-only mutation that must fail
flattening agreement, nested block exits, and invalid fallthrough.

## Trust boundary

The artifact-to-typed-AST adapter, pinned compiler, wire decoder, scalar
interpretation of upstream operator/control descriptions, and hash/evidence
collection remain trusted software. The structured tree rendering and wire
decoding are still trusted; the flattening from that rendered tree is checked
by the kernel.
Fresh byte identity binds these **two source snapshots** to their
compiler-emitted bodies under the pinned toolchain. It is not a proof
of compiler correctness, an authentication scheme, or a source-to-MIR
theorem. Contract predicates are not present in executable bodies and
the original source contract annotations are not enforced by this
adapter. Lean proves the modeled semantics/normalization and fixture
result laws only. The exact emitted ELF translation and machine proof
are a separate integration layer; no QEMU/physical hardware claim is
made by this workstream.
