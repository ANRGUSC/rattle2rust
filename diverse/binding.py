"""Bind SMT input to ELF bytes and to the precise Lean validate invocation."""

import hashlib, re
from r2r.build import code
from r2r.front import demand


def bind(elf, row, module):
    tag = "Kernel_app_" + row["id"] + "_" + row["arch"]
    base, raw = code(elf)
    sha = hashlib.sha256(elf.read_bytes()).hexdigest()
    demand(row["elf"] == sha and raw.hex() == row["text"], "stale ELF " + tag)
    segment = module.split("namespace " + tag + "\n")[1].split("end " + tag)[0]
    demand(
        f"ELF SHA-256 {sha} " in module
        and f"base := 0x{base:x}" in segment
        and f"entry := 0x{base:x}" in segment,
        tag,
    )
    data = segment.split("text := [")[1].split("]")[0]
    demand(
        bytes(int(s, 16) for s in re.findall(r"0x([0-9a-f]+)", data)) == raw,
        tag + " bytes",
    )
    compressed = row["arch"] == "rv32imc"
    pc = 0
    instructions = []
    for offset, op, *args in row["ops"]:
        demand(offset == pc, tag + " PC")
        size = 4 if raw[pc] & 3 == 3 else 2
        demand(compressed or size == 4, "compressed IM")
        pc += size
        term = "." + op + "".join(f" ({n})" if n < 0 else f" {n}" for n in args)
        instructions.append(f"({size}, {term})" if compressed else term)
    expect = ("C." if compressed else "") + "validate [" + ", ".join(instructions) + "]"
    demand(
        pc == len(raw) and "  apply " + expect in segment.splitlines(),
        tag + " decode mismatch",
    )
    demand(
        "theorem correspondence " in segment
        and "#print axioms " + tag + ".correspondence" in module,
        tag + " theorem",
    )
    return tag + ".correspondence"


def inputs(group):
    from pathlib import Path

    root = Path(__file__).resolve().parents[1]
    files = [
        "diverse/" + p + ".py"
        for p in ("binding", "check", "specifications", "machine", "images")
    ] + ["diverse/src/" + group + ".rt", "r2r/semantics.py", "r2r/front.py"]
    return {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in files}
