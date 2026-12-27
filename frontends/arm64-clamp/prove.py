"""Replay the same stored contract against two freshly linked leaf functions."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from elftools.elf.elffile import ELFFile

from build import HERE, Q2, build, checked
from replay_clamp import bind, check_models, compile_rs, link, run_lean

ARM = "b23f1f47dc74d0d7fb701cc2ffe31c31355ff483"


def prove(header, model, out):
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=model, text=True).strip() != ARM:
        raise ValueError("wrong arm2lean revision")
    if not subprocess.check_output(["lean", "--version"], text=True).startswith("Lean (version 4.37.1,"):
        raise ValueError("expected Lean 4.37.1")
    build(header, out)
    arm = out / "arm.elf"
    (out / "clamp.elf").rename(arm)
    with arm.open("rb") as stream:
        elf = ELFFile(stream)
        loads = [p for p in elf.iter_segments() if p["p_type"] == "PT_LOAD" and p["p_flags"] & 1]
        segment, = loads
        symbol, = elf.get_section_by_name(".symtab").get_symbol_by_name("clamp")
        if not (elf["e_machine"] == "EM_AARCH64" and elf.little_endian and
                segment["p_offset"] == segment["p_vaddr"] == elf["e_entry"] == symbol["st_value"] == 65536 and
                segment["p_filesz"] == segment["p_memsz"] == symbol["st_size"] == 12):
            raise ValueError("ARM executable segment differs from the Lean slice")

    record = json.loads((Q2 / "identity.json").read_text())
    rv = out / "clamp.elf"
    obj = out / "clamp-rust.o"
    compile_rs(out / "clamp.rs", obj, "rv32im")
    link(obj, rv, "clamp", "rv32im")
    checked(rv.read_bytes(), record["elf_sha256"], "RV32 ELF")
    mir = out / "clamp.rtb"
    mir.write_bytes(bytes.fromhex((Q2 / "clamp.rtb.hex").read_text()))
    manifest, code = bind(Q2 / "clamp.rt", mir, record["function"])
    check_models(out, "lean", manifest, code)
    for src in [Q2 / "LinkedClamp.lean", header, Q2 / "JointClamp.lean"]:
        target = out / src.name
        shutil.copyfile(src, target)
        if src == header:
            subprocess.run(["lean", "-o", "HeaderContracts.olean", target.name], cwd=out,
                           env=dict(os.environ, LEAN_PATH=str(out)), check=True)
        else:
            run_lean("lean", out, target, module=True)

    subprocess.run(["lake", "build", "Arm64.Machine"], cwd=model, check=True)
    env = dict(os.environ, LEAN_PATH=f"{out}:{model}/.lake/build/lib/lean")
    shutil.copyfile(HERE / "CrossClamp.lean", out / "CrossClamp.lean")
    cmd = ["lean", "-DwarningAsError=true", "CrossClamp.lean"]
    report = subprocess.check_output(cmd, cwd=out, env=env, text=True)
    print(report, flush=True)
    expected = "'Campaign7.Clamp.Joint.cross_backend' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in report.splitlines():
        raise ValueError("missing standard-axiom report")

    # Change CSEL's condition from CC to CS without touching the checked image.
    negative = out / "negative"
    negative.mkdir()
    shutil.copyfile(out / "CrossClamp.lean", negative / "CrossClamp.lean")
    mutant = bytearray(arm.read_bytes())
    mutant[65541] ^= 0x10
    (negative / "arm.elf").write_bytes(mutant)
    result = subprocess.run(cmd, cwd=negative, env=env, capture_output=True, text=True)
    if result.returncode == 0 or "is false" not in result.stdout:
        raise ValueError(f"condition mutation did not fail at decode: {result.stdout}")
    print("ARM condition mutation rejected")


if __name__ == "__main__":
    prove(*(Path(p).resolve() for p in sys.argv[1:]))
