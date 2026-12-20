"""Cross-check every compressed expansion via GNU disassembly of both encodings."""

from collections import Counter
from pathlib import Path
import json, re, struct, subprocess, tempfile
from machine import load, OUT, sha
from translate import action, P


def disasm(path, raw=False):
    opts = (
        ["-D", "-b", "binary", "-m", "riscv:rv32", "--adjust-vma=0x10000"]
        if raw
        else ["-d", "-j", ".text"]
    )
    text = subprocess.check_output(
        [P + "objdump", "-M", "numeric,no-aliases", *opts, path], text=True
    )
    for line in text.splitlines():
        m = re.match(r"\s*([\da-f]+):\s+([\da-f]{4,8})\s+(\S+)\s*(.*)", line)
        if not m:
            continue
        addr, word, ins, args = m.groups()
        args = re.split("[,()]", args.split("#")[0].split("<")[0].strip())
        yield int(addr, 16), int(word, 16), ins, args


def canonical(pc, ins, args):
    name = ins.removeprefix("c.")
    if name in ("lw", "sw", "lui"):
        pass
    elif name in (
        "slli",
        "srli",
        "srai",
        "andi",
        "addi",
        "add",
        "sub",
        "xor",
        "or",
        "and",
    ):
        args = [args[0], *args]
    elif name in ("beqz", "bnez"):
        name, args = name[:-1], [args[0], "x0", args[1]]
    elif name == "mv":
        name, args = "add", [args[0], "x0", args[1]]
    elif name == "li":
        name, args = "addi", [args[0], "x0", args[1]]
    elif name in ("jr", "jalr"):
        name, args = "jalr", ["x0" if name == "jr" else "x1", "0", args[0]]
    elif name in ("j", "jal"):
        name, args = "jal", ["x0" if name == "j" else "x1", args[0]]
    else:
        raise ValueError((pc, ins, args))
    return action(pc, name, args)


def check():
    counts = Counter()
    expansions = {}
    for split in ("dev", "held"):
        records = json.loads((OUT / (split + ".json")).read_bytes())
        for record in records:
            elf = OUT / f"{record['index']:03}" / "rv32imc"
            if sha(elf.read_bytes()) != record["rv32imc_sha256"]:
                raise ValueError("binary drift")
            _, code, _ = load(elf, True)
            pending = {pc for pc, (_, n) in code.items() if n == 2}
            for pc, w, ins, args in disasm(elf):
                if pc not in pending:
                    continue
                pending.remove(pc)
                if not ins.startswith("c."):
                    raise ValueError((pc, ins))
                pair = (code[pc][0], canonical(pc, ins, args))
                if expansions.setdefault(w, pair) != pair:
                    raise ValueError(("context dependence", pc))
                counts[ins] += 1
            if pending:
                raise ValueError("skipped halfwords")
    with tempfile.TemporaryDirectory(dir=OUT) as d:
        binary = Path(d) / "expanded"
        binary.write_bytes(
            b"".join(struct.pack("<I", v[0]) for v in expansions.values())
        )
        for (half, (word, goal)), (pc, w, ins, args) in zip(
            expansions.items(), disasm(binary, True), strict=True
        ):
            if w != word or action(pc, ins, args) != goal:
                raise ValueError((hex(half), goal, ins, args))
    return dict(
        occurrences=sum(counts.values()),
        distinct=len(expansions),
        forms=dict(sorted(counts.items())),
    )


if __name__ == "__main__":
    out = check()
    print(out)
    (OUT / "encodings.json").write_text(json.dumps(out, indent=2) + "\n")
