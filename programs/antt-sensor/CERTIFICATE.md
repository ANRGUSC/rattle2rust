# A sensor integrator from Rattle to RV32IMC

The application adds the two channels of each sensor reading, multiplies by
its duration and adds the contribution to a running total. All arithmetic
wraps at 32 bits. For example, starting at 0xfffffffa, a reading (1, 2, 3)
advances the total to 3. Swapping readings can preserve the final result
while changing the first displayed total. The certificate checks both.

## Replay

Install the Python project with `python3 -m pip install -e .` from the repository
root. With Lean 4.37.1 and the original C3 evidence archive, run

```sh
LEAN=/path/to/lean python3 -B programs/antt-sensor/certify.py \
  --archive /path/to/C3-Verification-Evidence.zip > application.json
diff -u programs/antt-sensor/observed/application.json application.json
```

The archive SHA-256 is
`0639e809be922ae53d5bfad4ef89ef688274737604a32c976b78b3ed00ede7fa`.
It supplies the two scalar producer records and the linked images. This
checkout supplies the stream source and application proof. Replay checks the
archive and rebuilds Lean modules in a fresh directory. No archived executable
or compiled Lean module is needed to run the proof.

For a fresh firmware build use [the C3 workflow](../../.github/workflows/antt-c3.yml)
or [reproduce.sh](reproduce.sh) with the prerequisites in [README](README.md).
The equivalent replay command for that output uses `--run /path/to/weighted-c3-...`
instead of `--archive`. Only archive mode includes the scalar archive report.
[The upstream job](../../.github/workflows/integrator-source.yml) separately builds
the concatenated source with the original compiler in a disposable workspace.
Compare the digest of its lib.rt with source_sha256 in the application report.

## What the kernel checks

Read [Application.correct and source_to_firmware](Application.lean) together.
The existential witness must parse from the supplied source and render back
to the same UTF-8 bytes. Each placement gets its own proof.

| Layer | Obligation |
| --- | --- |
| [Two functions](src/lib.rt) | [SourceSemantics](SourceSemantics.lean) checks the two postconditions against their typed wrapping operations for every u32 input and candidate result. |
| [Stream](application/stream.rt) | For every starting total and finite list, including the empty list, the parsed fold agrees with the specification. Each prefix gives one more line. The natural-number sum equals the returned word exactly when the sum is below 2^32. |
| [Firmware](ElfImage.lean) | Read the actual static ELF bytes, check the load map and entry, and connect the loaded code and data to the machine proof. |
| Live loop | For every nonempty buffer meeting the memory layout and register predicates, the modeled loop produces the source result and its ordered prefix stores. |
| Boot | From entry with the twelve linked readings, the modeled firmware emits 160 UART writes including END and reaches the first WFI. |

[The lowering](stream_lower.py) specializes the fold to the linked readings
and start value. The Rust harness supplies formatting and MMIO. The build
compares the generated loop with a frozen reference. Lean checks the resulting
images directly. No compiler correctness hypothesis connects the endpoints.

## Scope and cross-checks

The grammar covers this specific application. The two scalar functions have
explicit Rattle postconditions. The fold's functional specification and the
prefix observations are Lean statements. The source interpretation, specialized
RV32IMC instruction and grouped block models, memory layout and UART model
are part of the trust boundary. Execution assumes no interrupt or fault and
successful stores. A store does not guarantee physical delivery. The live loop
theorem begins at the loop head. Only the linked fixture has an entry theorem.

[The application report](observed/application.json) lists each axiom audit,
both ELF hashes and rejection counts. The checker also requires direct proof
dependencies. Mutations cover arithmetic, the contract, field selection,
accumulation, stale ELF serialization, entry, load address and code bytes.
[QEMU probes](RUNTIME.md) independently exercise the real loop at both
placements with [recorded results](observed/runtime.json). These finite tests
complement the universal loop proof.
