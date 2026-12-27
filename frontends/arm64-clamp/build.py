"""Rebuild one AArch64 leaf from the certified RV32 clamp inputs."""
import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q2 = HERE.parent / "campaign7-clamp"
sys.path[:0] = [str(Q2), str(HERE.parent / "campaign6-mir")]
from emit_rust import rust_from_mir
from rattlec.mir_codec import decode


def checked(data, expected, label):
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"{label} digest mismatch")
    return data


def prepare(header):
    record = json.loads(checked((Q2 / "identity.json").read_bytes(),
        "da571c07753622d1c1aca14109b569d1b1c70a7031b5ac906245c351ab958db1", "record"))
    checked(header.read_bytes(), record["contract"]["lean_module_sha256"], "header")
    checked((Q2 / "clamp.rt").read_bytes(), record["source_sha256"], "source")
    mir = bytes.fromhex((Q2 / "clamp.rtb.hex").read_text())
    checked(mir, record["mir_sha256"], "mir")
    fn, = [f for f in decode(mir)["functions"]
           if f["id"] == record["function_id"] and f["name"] == record["function"]]
    return checked(rust_from_mir(fn, "clamp").encode(), record["rust_sha256"], "rust")


def build(header, out):
    rust = prepare(header)
    if not subprocess.check_output(["rustc", "--version"], text=True).startswith("rustc 1.90.0 "):
        raise ValueError("expected rustc 1.90.0")
    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    linker = Path(sysroot) / "lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"
    out.mkdir()
    (out / "clamp.rs").write_bytes(rust)
    subprocess.run(["rustc", "--target", "aarch64-unknown-none", "--crate-type",
                    "lib", "-O", "--emit=obj", "clamp.rs"], cwd=out, check=True)
    subprocess.run([linker, "-flavor", "gnu", "-e", "clamp", "-Ttext=0x10000",
                    "-o", "clamp.elf", "clamp.o"], cwd=out, check=True)
    digest = "b42addd8df9df5285733bf6dfd46636f7be8a6471e0ad557f40899c2063dbf32"
    checked((out / "clamp.elf").read_bytes(), digest, "ARM64 ELF")
    print("ARM64 clamp ELF SHA256", digest)


if __name__ == "__main__":
    header, out = map(Path, sys.argv[1:])
    build(header, out)
