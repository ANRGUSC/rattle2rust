# Campaign 7: annotated power-setpoint clamp

A small, useful application kernel with an explicit, **original Rattle**
contract: limit a nonnegative power request to a positive ceiling, return the
requested setpoint whenever it fits, and otherwise saturate at the ceiling.
The two biconditionals in the postcondition characterize the result uniquely.

```rattle
#[total]
fn clamp(x: u32, limit: u32) -> u32
    requires { 0 < limit }
    ensures { (result ≤ limit) × (((result ≡ x) ↔ (x ≤ limit)) × ((result ≡ limit) ↔ (limit ≤ x))) }
{
    if x < limit {
        return x;
    }
    limit
}
```

The complete original source, including a small native smoke-test driver,
is [`clamp.rt`](clamp.rt). The proof target is the exported `clamp` leaf entry,
not the unverified driver, an entire OS, or real hardware.

## No hand-written Rust stand-in

1. Rebuild library interfaces using the exact pinned upstream Rattle
   compiler. Compile the original source bytes into a fresh `crate.rtb`.
   Its bytes must equal the complete checked-in hex snapshot, and the
   selected compiler function ID is `723838bb93a7f5b5`.
2. Decode the real packed bodies and kernel-check the structured MIR
   flattening and normalization using the reusable Campaign 6 proofs.
   Generate typed Rust **from those decoded MIR statements** with
   [`emit_rust.py`](emit_rust.py), not by replacing the source body or
   removing source annotations. Rust requires initialized local reads.
   Compile/link the emitted Rust into an RV32IM ELF.
3. `LinkedClamp.lean` uses the exact linked ELF bytes as input to the
   Campaign 6 machine decoder and symbolic evaluator. Its semantic
   expression must agree with the compiler MIR for every input register
   valuation. The result is `min(x,limit)`, not just a bound. A successful
   certificate proves return in the modeled instruction budget.
4. AnTT2Lean at the pinned commit rebuilds the actual compiler-elaborated
   header via its native host, checks original Requires/Ensures, parameter
   types and effects in both AnTT kernels, and exports the scalar
   predicates by content identity. It generates `HeaderContracts.lean`
   from the same fresh source bytes; no manual Lean pre/post replacement.
5. `JointClamp.lean` composes the actual generated header's pre/post with
   the decoded MIR and exact ELF, using the general
   `mir_contract_to_elf` theorem. The final bundled
   `Campaign7.Clamp.Joint.source_bound_end_to_end` includes equality of the
   source hash, bodies hash and item identity and proves termination/return
   and the original exported postcondition on every input satisfying its
   precondition. `every_return` and `exact_exported_result` expose the
   all-return and unique-result laws.

The full-machine step separately exercises 284 positive-ceiling cases in
QEMU, plus three zero-ceiling boundary cases outside the specified domain.
The proof covers all inputs symbolically, independent of test coverage.
The valid-encoding BLTU→BGEU mutation fails both the kernel certificate and
the QEMU comparison; a changed MIR comparison fails the universal result
law. Negative controls also reject altered source/precondition, corrupted
wire checksum, invalid local index, unsupported calls, changed compiler
header, changed scalar export and mismatched source/MIR/item metadata.

## One identity record

[`identity.json`](identity.json) names the source, the elaborated contract, the
compiler MIR, the emitted Rust, the linked ELF and the final theorem in one
place. `check_joint.py` compares every entry, after both repositories rebuilt
their parts, and refuses any difference. It hashes the source, header, Lean
contract module, MIR, Rust and ELF files itself. The AnTT content hashes and
the scalar export's hash are those that the header replay computed and
reported. The Rust and ELF bytes are reproducible with Rust 1.90.0.

## Reproduction

Use the CI job as the exact dependency recipe. The machine proof requires
Python 3.11+, the pinned public Rattlec checkout, Lean 4.37.1, Rust 1.90.0
with `riscv32im-unknown-none-elf`, clang 19 and QEMU user-mode.
`replay_clamp.py` requires a fresh output directory and a clean checkout of
the pinned upstream Rattle source with the pinned compiler executable:

```sh
PYTHONPATH=/path/to/rattlec python3 frontends/campaign7-clamp/replay_clamp.py /tmp/clamp-machine \
  --rattle-root /path/to/upstream/rattle --lean /path/to/lean
```

For the fresh compiler-header proof, use the exact pinned AnTT2Lean
checkout and its documented `campaign7/annotated-clamp/replay.py` against
`/tmp/clamp-machine/live/source.rt`. Then:

```sh
python3 frontends/campaign7-clamp/check_joint.py \
  --machine /tmp/clamp-machine --header /tmp/clamp-header --lean /path/to/lean
```

The integrated CI uploads exact source, MIR, Rust, ELF, compiler header
exports, readable Lean modules, audits, QEMU artifacts, hashes and reports.

## Evidence boundary

This is executable proof-carrying translation validation for one annotated
u32 application kernel, not a theorem about every Rattle or RV32 program.
The pinned source compiler, header extraction/translator, packed wire parser,
rendering of raw MIR, and correspondence of the restricted operational model
to upstream MIR remain trusted; source/bodies hash identity does not prove
compiler correctness. The actual Rust emitter and optimizing Rust/LLVM/link
output are checked by a separate proof against the modeled MIR for this ELF.
The RV32 model is a restricted immutable, self-contained leaf function model:
a RET is an abstract return value, not a whole-system ABI or arbitrary
caller proof. Original contract projection is checked by both AnTT kernels;
the application body correctness is accounted for by the independent Lean
MIR/ELF proof, not claimed to be an upstream full verdict. No real hardware
or physical power control is invoked.
