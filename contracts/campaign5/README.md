# Campaign 5: compositional scalar-fragment verification

This experiment replaces a collection of separate source/machine correctness
proofs with one reusable translation-validation theorem for a formally defined
fragment. It handles programs with two unsigned 32-bit arguments, one
accumulator, wrapping addition/subtraction/multiplication, xor, and, or, and a
straight-line result using the second input as an invariant operand. The
typed source AST is an arbitrarily long list of these operations.

## What is proved

- `lowering_correct`: for every source program and two words, the typed
  Rust wrapping-operation IR preserves the source evaluator.
- `machineEval_correct`: for every sequence of admitted RV32IM instructions
  (including register operand reversals for commutative operations), register
  execution equals the corresponding normalized Rust IR.
- `validated_elf_correct`: a successful executable structural check on a
  linked ELF implies equality of all modeled machine results and source
  results, for every pair of 32-bit inputs. The checker compares complete
  instruction/operand sequences, not sampled evaluations.
- `validated_elf_execution`: the accepted code also has a finite small-step
  execution from the linked entry PC to the return-address marker, with the
  same source result. Each non-return advances PC by four bytes.
- `composed` and `composed_every_return`: a source-level proof of its contract,
  plus explicit bidirectional domain/result correspondence to an AnTT
  contract and a successful ELF check, imply existence of a machine result
  and contract correctness for every result.
- `validated_source_correct`: exact source-string recognition is checked
  independently for the ordinary canonical fixtures; the contracted
  subtraction fixture instead has its own canonical clause-bearing source.

The contract condition is intentionally explicit: a proof in Lean about the
interpreted source is not in itself a proof that arbitrary upstream AnTT
elaboration agrees with that interpretation. The contract interface is
designed to accept a separately checked AnTT-to-Lean bridge. The
`equal_sub` fixture checks actual Rattle2Rust compilation of an explicitly
contracted source with an inhabited precondition and a nontrivial
postcondition; the Lean theorem proves that equal inputs return zero. It
does not claim this repository alone checked upstream AnTT elaboration.

## Reproduce

On Linux with Rust 1.90.0, the `riscv32im-unknown-none-elf` target, Lean
4.37.1, Clang 19 and QEMU user mode:

```sh
python3 -m venv .venv
.venv/bin/pip install -e .
LEAN=/path/to/lean .venv/bin/python contracts/campaign5/replay.py /tmp/new-scalar-proof-dir
```

The output directory must not already exist. It contains the actual Rattle
sources, Rust emitted by the existing project compiler, linked ELF files,
QEMU test executables, the generated Lean proof, and the kernel axiom audit.
The CI job fails on missing proofs, failed QEMU comparisons, missing report,
missing audit, or forbidden axioms. The negative controls reject a changed
opcode, missing return, trailing data, out-of-range byte, interrupted code
sequence, malformed ELF magic, truncated ELF and a mismatched source program.

## Trust and boundaries

The exact ELF is read by a Lean elaborator from the compiled artifact, and
Lean checks its single RX PT_LOAD segment and entry before decoding all of
that segment. The ELF file reader, source interpretation, subset of ISA
semantics and caller/loader assumptions are trusted. Only the listed exact
RV32IM encodings are admitted; no compressed instruction, arbitrary register,
memory, loop, branch, standard library, whole-crate or MIR semantics are
claimed. The mode is an isolated, uninterrupted register-only leaf with a
valid aligned entry and legal ABI continuation; the model is not a full
CPU or hardware model. QEMU tests an independent executable runner using
the same compiled text bytes and a concrete return address. It is not the
universal proof.

Rust compiler correctness is not presumed, but the validator intentionally
refuses optimized instruction sequences it cannot justify. This is a useful
fail-closed, structurally general baseline, not a complete compiler theorem
for Rattle or Rust. The bridge to arbitrary upstream Rattle/AnTT syntax and
MIR and an independent proof relating this small-step semantics to RV2Lean's
full ISA model are future extensions.
