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
the ELF loader or run on hardware. The RV32 theorem covers only its recorded
ELF. An ARM64 proof still needs to relate the low 32 bits of incoming x0 and
x1 to CompilerElaborated.pre and the low 32 bits of returned x0 plus both
original inputs to CompilerElaborated.post for arbitrary upper halves.
