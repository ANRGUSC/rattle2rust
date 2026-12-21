# Complete embedded application eligibility

**Conclusion:** the C3 optimizer-rule results in this draft do not certify a complete application. The best existing original-proof workflow I found was upstream Rattle's full RFC 1950 Zlib compressor/decompressor round trip. Its checked whole-application proof export and an equivalent RV32 executable were not available at the pinned revision. I did not replace it with a different codec, level-zero-only demonstrator, or weaker statement.

## Frozen target

- [Rattle Zlib round trip](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib/round_trip), commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`.
- [Original source](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib/round_trip/src/main.rt) documents a full application: compress its command-line bytes, decompress them, compare recovery, and repeat across levels 0–10. Freeze the original `round_trip` result guarantee `result ≡ Some data.now`, its linkage to `comes_back = true` and `main = 0`, and the original permitted resource-exhaustion behavior. A successful process exit alone is not a complete preservation check.
- The original [proof source](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib/round_trip/proofs/Guarantee.antt) consumes compiler-generated `Rattle.round_trip.crate.needs`; the loop invariant separately depends on compiler-generated `.given`. Those are not ordinary standalone declarations. The checkout has proof scripts, not the generated checked whole-program export or an ELF. The upstream repository describes itself as an unmaintained research preview, so this establishes a complete reference workload, not a maintained embedded deployment.

## What was attempted

| Fresh, original-source probe | Result |
|---|---|
| Compile original `round_trip` proof module with pinned AnTT, then mount actual upstream `RattleGenerated.Prelude` | Source-only probe stops at the missing Prelude *mount*. The Prelude exists upstream. With its real package mounted, AnTT elaborates 258 dependency modules and then stops at absent app-specific `Rattle` namespaces; 0 app-proof items admitted. |
| Export the checked proof | Both `antt-export` attempts exit 1 and produce no export. |
| Compile the exact independent Zlib reference specification | 58 declarations admitted, but `Rattle.format.types` (compiler-generated constant tables) is missing. `Tables`, `Deflate`, and `Zlib.decode` are not admitted; `antt-export` exits 1. |
| Translate proof to Lean, match RV32 bytes, replay the complete app in C3 QEMU | Not attempted on a guessed/disconnected substitute. |

Run the source-frontier probe with AnTT and its exporter built by the pinned toolchain:

```sh
python3 programs/antt-c3-caller/probe_whole_app.py /path/to/pinned/rattle /path/to/new/output
```

It reads only pinned Git objects, records source hashes, rechecks in new directories, and retains the check/export logs plus an explicit blocked verdict. The expected absent artifact is not a claim about what upstream could prove when its full build is available.

## Alternatives checked

| Candidate | Why it doesn't supply this proof chain |
|---|---|
| [Open Rattle roadmap](https://github.com/openrattleorg/rattle/blob/3f39b3704741b973366ff56e7520ede842e52450/ROADMAP.md) | The fork still lists even **Linux RV64GC** as a future machine-level target. Its host-side AnTT progress does not provide an RV32 bare-metal application or the pinned original Zlib export. |
| [ESP32-S3 clock simulator extension](https://github.com/qinwenshi/rattle/blob/45de68cc79a6b796b6a0d4f603c5ad0a6e219d57/tools/esp32s3-sim/README.md) | Demonstrates emulated display traffic on Xtensa, not RV32; firmware and ROM images are not in the repo, and the documented execution is not a checked AnTT functional guarantee. |
| [ESP-IDF Miniz interface](https://github.com/espressif/esp-idf/blob/4c2820d377d1375e787bcef612f0c32c1427d183/components/esp_rom/include/miniz.h) | Relevant maintained embedded compression implementation, but Rattle's AnTT theorem is about a different implementation. Matching byte samples cannot transfer the theorem to Miniz. |
| [RustFlows portability tool](https://github.com/732857315/rustflows/blob/d683d115b52bf06154c648fa7df7235f753c5b1b/README.md) | Its README describes Rust/LLVM execution and conversion of decidable contracts to assertions or Kani obligations, with original AnTT verification as a separate x86 Linux step. That is not a checked original whole-app export bound to the embedded image. |

I did not find a maintained embedded workflow that already met all three criteria: checked original AnTT artifact, linked RV32 implementation of the same claim, and reproducible C3 run. This is a targeted source/public artifact search, not a proof that no such workflow exists. A newly authored AnTT proof for an existing embedded implementation would be a different result and would need its own source theorem and binary binding.

## Official producer workaround

Ran `bash bootstrap/mounts/generate.sh` at the pinned x86-64 Linux root. It exited 0 and generated 21 bootstrap/backend mounts, but none for `format`, `zip`, or `round_trip`. These mounts are not a substitute for the compiler's application-specific products. The real Prelude was mounted from checked-in `logic/generated`, so the remaining frontier is not absence of that generic source namespace.

The official path is `./bootstrap.sh` or a legitimate matching prebuilt `build/rattle`, then:

```sh
bazel build --define=variant=lean-zip //examples/zlib/format //examples/zlib/round_trip
```

The Bazel `contracts`, `theorem`, and `typing` actions are defined in `bazel/proofs.bzl`; the default `//:bootstrapped` compiler target copies the existing `build/rattle`. Neither it nor `build/checked` is present, and the release cache mechanism `--define checked=take` covers standard library and base logic targets, not the Zlib application theorem. The upstream standalone `bootstrap/recheck/recheck.sh` requires compiler-produced verdict and `.oantt` caches; it cannot generate them. Stage 1 has no prover, and the documented AnTT-only stage0 route leaves contracts unchecked and needs 17 GB for the `std` name pass even at one job (9.7 GiB total here).

Verified the official Bazel 9.3.1 binary SHA-256 `7f775b54bbec487efaf0f49ccda1d2ed02cd34f582edfdd6aeeec76e39ef585c`. The exact same target analysis with `--nobuild` initially exited 32 on the Bazel Central Registry TLS trust chain before resolving the graph, not on a Zlib proof or action. The 150-second retry with `--host_jvm_args=-Djavax.net.ssl.trustStore=<scratch-truststore>` (the environment-designated CA, TLS verification retained) loaded both requested packages before exiting 124 on timeout. It did not complete graph analysis or invoke application actions. No application build, trust relaxation, cache substitution, or higher-memory host provisioning was performed.

## What would reopen the original-proof path

Obtain a verified x86 build's version-pinned original Prelude mount, crate `.needs` and `.given` obligations, generated format tables, and their transitive admitted proof export. The upstream [compiler build](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source) documents an x86-64 Linux bootstrap requiring 32 GiB; this runner has under 10 GiB total and no matching checked compiler bundle. Even a successful x86 build only closes the **source-artifact** gap. The separate RV32 gate is to demonstrate the same whole workflow, all 11 levels and original behavior under explicit allocation, firmware I/O and runtime assumptions, and bind its proof to the actual linked image. A printed “success,” an independent codec round-trip, or the existing optimizer slice and its proven helper would not meet that gate.
