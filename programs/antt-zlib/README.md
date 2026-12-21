# Rattle Zlib round trip

This target uses the original `examples/zlib/round_trip/src/main.rt`, its checked contracts and the upstream `lean-zip` variant. The build selects all twenty crates from [anthropics/rattle at 3237c1496](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib). The upstream application compresses and decompresses the input for every level from 0 through 10. It returns 1 if any byte comparison fails.

The source postcondition of `round_trip` requires `Some data.now`. The main guarantee has a narrower scope. It requires no I/O, status zero, no panic and totality under the upstream assumptions. Resource exhaustion can still abort the program. A successful native execution, a checked x86-64 verdict, an independent kernel replay and a proof for RV32 are distinct results.

## Reproduce on Linux x86-64

Use Python 3.11 or later and a fresh checkout. To install the third-party compiler used by the workflow, verify both digests before running it. The upstream source build also works if the resulting binary matches the pinned digest.

```sh
set -eu
src=$(mktemp -d)
git -C "$src" init -q
git -C "$src" fetch --depth=1 https://github.com/anthropics/rattle 3237c1496bb7566637d2bacf51c67d8c984d4e56
git -C "$src" checkout -q FETCH_HEAD
root="$src/rattle"
archive=$(mktemp)
curl -fsSL --retry 3 -o "$archive" https://github.com/CS21B043/rattle-bench/releases/download/rattle-3237c1496/rattle-3237c1496-x86_64-linux.tar.zst
echo "05c736b843a8db2713e532f3c047bb35ba4d3f7d05e24341dc5c36dc4b74af8d  $archive" | sha256sum -c -
mkdir -p "$root/build"
tar --zstd -xf "$archive" -C "$root/build" --strip-components=1
echo "f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0  $root/build/rattle" | sha256sum -c -
cd programs/antt-zlib
python3 -B -m unittest -v
python3 -B smoke.py "$root" "$root/build/rattle" --memory
python3 -B interpret.py "$root" "$root/build/rattle" --out /tmp/zlib-unproved-mir
```

Both quick paths are **unproved**. `smoke.py` builds native code and runs seven cases including every nonzero byte and lengths on both sides of a DEFLATE block boundary. The command-line interface cannot convey embedded NULs. The optional memory probe caps the whole process's virtual address space. The recorded [local sample](smoke-linux-x86_64.json) returned zero at 512 MiB and trapped at 270 MiB. SIGTRAP is an observation under a cap. It establishes neither a precise heap requirement nor a guaranteed out-of-memory outcome. Omit `--memory` on hosts with a different address layout.

`interpret.py` emits each crate's interface, layouts and MIR, and runs Rattle's own interpreter on default inputs. It changes only isolated temporary copies. The [recorded comparison](interpret-linux-x86_64.json) shows why verification must bind the source contract.

| Program | Source changed | MIR changed | Result |
| --- | --- | --- | --- |
| Original | No | No | 0 |
| Inverted byte comparison | Yes | Yes | 1 |
| Added `requires { level ≡ 0 }` | Yes | No | 0 |

## Proof-bearing build

Use a machine with at least 32 GiB RAM and Bazelisk providing `bazel` at the checkout's version. The hosted workflow attempts the same build on a smaller runner with swap. The Python entry point takes the pinned checkout and a **new** output directory outside it.

```sh
python3 -B export.py "$root" /tmp/zlib-checked
```

The producer runs the normal Bazel proof targets in a fresh output base, disables released proof imports and keeps the upstream `-O3 --whole-program --no-fallback` verdict. It checks the linked x86-64 ELF against the published executable and runs all seven cases. It takes the verdict's actual ordered arguments from Bazel, reruns that step with `--mir`, and exports the linked MIR together with the checked AnTT objects for the application and format tables.

The final `manifest.json` records upstream and compiler pins, source byte ranges, the five tables, object imports, hashes and executions. Treat a directory without this manifest as a partial diagnostic. The object index only reads headers. The compiler and its AnTT checker are in the trust base. The exported object slice omits dependencies needed for stand-alone kernel replay. None of these steps establishes a translation of the codec or its resource behavior to ESP32-C3.

## Optional independent kernel check

To check the cache-quoted program and main claim with both AnTT kernels, supply a separate clean checkout of the identical commit and a Rust toolchain suitable for building upstream AnTT. Use a machine with ample RAM. Upstream reports roughly 41 GB for its own compiler with both kernels, and the peak for this program is unmeasured.

```sh
JOBS=2 python3 -B export.py "$root" /tmp/zlib-rechecked --kernel-root "$fresh/rattle"
```

The optional path builds `antt` and `antt-core` with Cargo's locked dependencies. It derives the claim record from the original `Guarantee.antt`, hands caches to upstream `bootstrap/recheck/recheck.sh` in resolved link order and uses `KERNEL=both`. Its successful result includes the final listing and the core proof of the claim. It checks the cache-quoted program. The on-disk MIR serialization and the optimizing x86-64 executable still rely on the producer. Keep the second checkout isolated from the producer for adversarial builds. This path requires the live build caches. The exported slice alone is insufficient.

## Binary interoperability

```sh
python3 -B interop.py "$root" "$root/build/rattle"
```

The original upstream `compress` and `decompress` filters read standard input, so this check includes embedded NULs and all 256 byte values. Both use the same lean-zip variant as the application. The [recorded run](interop-linux-x86_64.json) covers ten inputs, including block boundaries and a deterministic incompressible sample.

- All 110 Rattle streams at levels 0 through 10 recovered the original bytes in both Rattle and Python's zlib decoder. The test checks the length bound, advertised window, end of stream and absence of trailing bytes.
- Rattle decoded 100 independent zlib streams generated at levels 0 through 9.
- Rattle rejected 220 truncated or checksum-corrupted streams with status 2 and no output.

This is an unproved native interoperability check. Its digest for each set of eleven streams hashes their bytes in level order, each preceded by its length as an unsigned 64-bit little-endian integer.

## RV32 execution

The [bounded firmware replay](rv32/README.md) runs the source-derived lean-zip graph on QEMU virt and ESP32-C3, checks streams against the native producer, and isolates the first arena exhaustion with a register trace and a Lean capacity theorem.
