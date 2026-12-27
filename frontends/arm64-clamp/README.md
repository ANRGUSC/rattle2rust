# An ARM64 build of the Campaign 7 clamp

On Linux x86-64 with Python 3.12 and rustup, start at the repository root.
Use sibling checkouts of ANRGUSC/rattlec at ef9a3c67d6da5f73517715df1ac9d60f8fe9db5c
and ANRGUSC/antt2lean at d6978a3056. In a fresh virtual environment run

```sh
rustup toolchain install 1.90.0 --profile minimal --target aarch64-unknown-none
export RUSTUP_TOOLCHAIN=1.90.0 PYTHONPATH="$PWD/../rattlec"
python -m pip install pyelftools==0.33 unicorn==2.1.4
header=../antt2lean/campaign7/annotated-clamp/evidence/HeaderContracts.lean
python frontends/arm64-clamp/test_build.py "$header"
python frontends/arm64-clamp/build.py "$header" /tmp/new-clamp-output
```

Use a new output directory. The builder pins the existing Campaign 7 identity
record by digest, checks the source, exported Lean header and stored MIR, then
decodes the selected function and checks the emitted Rust against the RV32
record. The separate AArch64 ELF digest is
`b42addd8df9df5285733bf6dfd46636f7be8a6471e0ad557f40899c2063dbf32`.
The bare-metal ELF contains one leaf at 0x10000. A caller must supply x30.

The test rejects an altered header and checks that the ELF entry is the
12-byte clamp symbol. It emulates those text bytes with seven unsigned
boundary values for each argument and two choices per upper register half
(196 calls). It checks return to x30 and the low 32 bits of x0 against
unsigned minimum. A zero limit exercises behavior outside the precondition.

This uses stored artifacts. It does not replay the upstream compiler, validate
the ELF loader or run on hardware.
The emulator check is separate from the proof below.

## Rebuild both ELFs and check the joint theorem

Start with this revision of rattle2rust on Linux x86-64. Use clean checkouts,
Git, rustup, Python 3.12 with venv, and the Lean 4.37.1 Linux distribution
(with lean and lake on PATH). From the repository root in Bash run

```bash
set -eu
work=$(mktemp -d)
git clone https://github.com/ANRGUSC/rattlec "$work/rattlec"
git -C "$work/rattlec" checkout --detach ef9a3c67d6da5f73517715df1ac9d60f8fe9db5c
git clone https://github.com/ANRGUSC/antt2lean "$work/antt2lean"
git -C "$work/antt2lean" checkout --detach d6978a30569bf3d145b007c60ce83cfef0e6ec44
git clone https://github.com/ANRGUSC/arm2lean "$work/arm2lean"
git -C "$work/arm2lean" checkout --detach b23f1f47dc74d0d7fb701cc2ffe31c31355ff483
rustup toolchain install 1.90.0 --profile minimal --target aarch64-unknown-none --target riscv32im-unknown-none-elf
export RUSTUP_TOOLCHAIN=1.90.0 PYTHONPATH="$work/rattlec"
python3.12 -m venv "$work/env"
p="$work/env/bin/python"
"$p" -m pip install pyelftools==0.33 unicorn==2.1.4 z3-solver==4.15.4.0
header="$work/antt2lean/campaign7/annotated-clamp/evidence/HeaderContracts.lean"
"$p" frontends/arm64-clamp/test_build.py "$header"
"$p" frontends/arm64-clamp/prove.py "$header" "$work/arm2lean" "$work/proof"
sha256sum "$work/proof/arm.elf" "$work/proof/clamp.elf"
```

The script checks both ELF hashes and the ARM executable segment layout.
It builds the Campaign 7 RV32 proof and ARM2Lean machine model, then checks
`Campaign7.Clamp.Joint.cross_backend` with only propext, Classical.choice
and Quot.sound. It requires a changed MIR comparator and an inverted ARM
select condition to fail. Existing warnings from the pinned HeaderContracts
module are allowed. The new proof treats warnings as errors.

For matching low 32-bit arguments in ARM x0/x1 and RV32 a0/a1 satisfying
the exported precondition (positive limit), both runs satisfy the same
exported postcondition and agree on the unsigned result. The proof retains
the source, MIR and compiler item equalities. The ARM argument upper halves
are arbitrary. The ARM state starts at 0x10000 and returns after three steps
to x30, which must differ from each instruction address. The RV32 bound is
32 steps. Zero-limit calls lie outside this theorem.

The ARM elaborator reads the 12 executable bytes at file offset 0x10000
from arm.elf. Digest checks, segment selection, the stored compiler export,
MIR decoder, adapter and contract exporter remain trusted alongside the
Lean kernel and the two machine models. There is no proof of source parsing,
compiler correctness, ABI conformance beyond the stated registers, or a
whole firmware image. No Rattle compiler, QEMU or physical board is required
for the joint replay.
