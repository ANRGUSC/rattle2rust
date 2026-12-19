"""Build isolated adapters around exact source slices from the frozen manifest."""

import sys, subprocess, json, re, hashlib, tarfile, io
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import provenance
from r2r.front import demand
from r2r.proof import ROOT

OUT = ROOT / "build/upstream"
ROWS = {r["id"]: r for r in provenance.frozen()}
PINS = json.loads((HERE.parent / "sources.json").read_text())


def source(key, cache):
    pin = PINS[key]
    member = pin["member"]
    file = cache / (member or key)
    if not file.exists():
        data = provenance.fetch(pin["url"])
        if member:
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as t:
                data = t.extractfile(member).read()
        demand(hashlib.sha256(data).hexdigest() == pin["sha256"], key)
        file.parent.mkdir(exist_ok=True, parents=True)
        file.write_bytes(data)
    data = file.read_bytes()
    demand(hashlib.sha256(data).hexdigest() == pin["sha256"], key)
    return data.decode().splitlines(keepends=True)


def body(lines, line):
    text = "".join(lines[line - 1 :])
    level = 0
    for m in re.finditer(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|[{}]', text, re.S):
        if m[0] == "{":
            level += 1
        elif m[0] == "}":
            level -= 1
            if level == 0:
                return text[: m.end()]
    raise ValueError(line)


def render(template, cache):
    used = {}

    def expand(m):
        key = m[1]
        if ":" in key:
            file, line = key.split(":")
            text = body(source(file, cache), int(line))
        else:
            r = ROWS[key]
            text = body(source(r["file"], cache), int(r["line"]))
            demand(r["symbol"] in text.splitlines()[0], key)
        used[key] = hashlib.sha256(text.encode()).hexdigest()
        return text

    return re.sub(r"@([a-z_0-9:]+)@", expand, template), used


def compile_unit(unit, cache):
    p = HERE / unit
    text, used = render(p.read_text(), cache)
    OUT.mkdir(exist_ok=True, parents=True)
    src = OUT / unit
    src.write_text(text)
    ir = src.with_suffix(".ll")
    if p.suffix == ".cpp":
        args = [
            "clang-19",
            "--target=riscv32",
            "-march=rv32im",
            "-std=c++20",
            "-O3",
            "-fno-vectorize",
            "-fno-slp-vectorize",
            "-ffreestanding",
            "-S",
            "-emit-llvm",
        ]
    else:
        args = [
            "rustc",
            "+1.90.0",
            "--edition=2021",
            "--target=riscv32im-unknown-none-elf",
            "--crate-type=lib",
            "-Copt-level=3",
            "-Cpanic=abort",
            "-Cno-vectorize-loops",
            "-Cno-vectorize-slp",
            "--emit=llvm-ir",
        ]
    subprocess.run(args + [unit, "-o", ir.name], cwd=OUT, check=True)
    return ir, used


if __name__ == "__main__":
    for unit in sys.argv[2:]:
        compile_unit(unit, Path(sys.argv[1]))
