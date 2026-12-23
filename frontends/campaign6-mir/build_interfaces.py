"""Build only upstream scalar fixture interfaces using pinned CLI.

The command order and flags mirror upstream bootstrap/steps.sh source_step.
No proof build or native code generation is needed to emit bodies.
"""
import hashlib
from pathlib import Path
import subprocess

from extract import PIN

COMPILER_SHA = "f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0"
LIBS = {
    "core": (), "os": ("core",), "access": ("core", "os"),
    "heap": ("core", "access", "os"), "global": ("core",),
    "alloc": ("core", "global"),
    "std": ("core", "access", "alloc", "global", "heap", "os"),
}


def verify_checkout(root: Path):
    head = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if head != PIN:
        raise ValueError(f"expected upstream pin {PIN}, got {head}")
    if subprocess.check_output(["git", "-C", str(root), "status", "--porcelain", "--untracked-files=no"], text=True).strip():
        raise ValueError("modified upstream tracked files")
    binary = root / "build/rattle"
    if hashlib.sha256(binary.read_bytes()).hexdigest() != COMPILER_SHA:
        raise ValueError("unexpected upstream compiler binary")
    return binary


def build_interfaces(root: Path):
    binary = verify_checkout(root)
    def library(name, ext):
        return root / "bazel-bin/library" / name / (name + ext)
    for lib, deps in LIBS.items():
        output = library(lib, ".rti")
        output.parent.mkdir(parents=True, exist_ok=True)
        cmd = [binary, "interface", "--library-crates", ",".join(LIBS),
               "--crate-name", lib, "--output", output, "--codegen-output", library(lib, ".rtc")]
        for dep in deps:
            cmd.extend(["--interface", library(dep, ".rti"),
                        "--codegen-interface", library(dep, ".rtc")])
        cmd.append(root / "library" / lib / "src/lib.rt")
        subprocess.run(cmd, cwd=root, check=True, timeout=180)
        print("interface", lib, hashlib.sha256(output.read_bytes()).hexdigest(), flush=True)
    return binary
