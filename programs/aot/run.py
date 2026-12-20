"""Compile individual Rattle translations and compare with RV32 C++ execution."""

import argparse
import concurrent.futures as cf
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
from emit import generate, FORMS, operation

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IMAGE = HERE.parent / "image"
OUT = ROOT / "build/aot"
INPUT = ROOT / "build/images"
sys.path.insert(0, str(ROOT))
from r2r.program import lower, compile_lowered
from r2r.grammar import grammar
from r2r.build import command


def sha(x):
    return hashlib.sha256(x).hexdigest()


def manifest():
    raw = (HERE.parent / "frozen.json").read_bytes()
    if sha(raw) != "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76":
        raise ValueError("manifest drift")
    return json.loads(raw)["programs"]


def inputs(i):
    record = manifest()[i - 1]
    directory = INPUT / f"{i:03}"
    data = (directory / "ref2.bin").read_bytes()
    expected = (directory / "ref2.frames").read_bytes()
    app = (directory / "app.json").read_bytes()
    ref = json.loads((IMAGE / "ready.json").read_bytes())[i - 1]
    info = json.loads((IMAGE / "open.json").read_bytes())[i - 1]
    if (
        ref["index"] != i
        or info["index"] != i
        or record["blob"] != info["blob"]
        or sha(app) != info["sha256"]
    ):
        raise ValueError("image mismatch")
    rows = json.loads(app)["code"]
    n, steps = struct.unpack_from("<II", data)
    initial = data[8 + 8 * n :]
    if (
        n != len(rows)
        or steps != ref["steps"]
        or len(initial) != 132 + 524288
        or initial[:132] != bytes(128) + struct.pack("<I", 65536)
        or sha(initial[132 + 65536 : 132 + 65536 + 4 * n]) != ref["code_sha256"]
        or sha(expected) != ref["trace_sha256"]
        or len(expected) != steps * 132 + 393216
    ):
        raise ValueError("fixture drift")
    return rows, initial, steps, expected, info


def ops():
    source = (HERE / "Ops.rt").read_text()
    if source != "".join(operation(*form) for form in FORMS):
        raise ValueError("primitive drift")
    return source


def driver():
    # No opcodes, operands or expected outputs are transferred to the runner.
    text = (IMAGE / "replay.rs").read_text()
    for old, new in [
        ("    let mut code = [0u32; 32768];\n", ""),
        ("    input(&mut code[..2 * len]);\n", ""),
        ("        let i = (pc - 65536) / 2;\n", ""),
        (
            "program::program(&mut s, code[i], code[i + 1], reject);",
            "program::program(&mut s, 0, 0, reject);",
        ),
    ]:
        if text.count(old) != 1:
            raise ValueError("driver drift")
        text = text.replace(old, new)
    return text


def compile_and_test(i):
    rows, initial, steps, expected, info = inputs(i)
    d = OUT / f"{i:03}"
    d.mkdir(parents=True, exist_ok=True)
    entry, parts = generate(rows)
    with tempfile.TemporaryDirectory(dir=d) as path:
        work = Path(path)
        code = lower(entry, work)
        for part in parts:
            grammar(part, work / "grammar")
    helpers = "".join(parts) + ops()
    src = entry + helpers
    (d / "Program.rt").write_text(src)
    (d / "replay.rs").write_text(driver())
    results = dict(
        index=i,
        source_sha256=sha(src.encode()),
        sketch_words=info["words"],
        total_words=len(rows),
        steps=steps,
        trace_sha256=sha(expected),
    )
    for target in ("rv32im", "rv32imc"):
        lib = compile_lowered(code + helpers, d, target)
        elf = d / target
        command(
            [
                "rustc",
                "+1.90.0",
                "--edition=2021",
                "--target=riscv" + target[2:] + "-unknown-none-elf",
                "-Copt-level=2",
                "-Cpanic=abort",
                "--extern",
                "program=" + str(lib),
                d / "replay.rs",
                "-o",
                elf,
            ]
        )
        p = subprocess.run(
            ["qemu-riscv32", elf],
            input=struct.pack("<II", len(rows), steps) + initial,
            capture_output=True,
            timeout=20,
        )
        if p.returncode or p.stdout != expected:
            raise ValueError((i, target, p.returncode, len(p.stdout), sha(p.stdout)))
        results[target + "_sha256"] = sha(elf.read_bytes())
    print(i, len(rows), steps, flush=True)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("split", choices=["dev", "held"])
    parser.add_argument("--jobs", type=int, default=5)
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=OUT) as p:
        grammar(ops(), Path(p))
    indexes = range(1, 81) if args.split == "dev" else range(81, 101)
    with cf.ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(compile_and_test, indexes))
    (OUT / (args.split + ".json")).write_text(json.dumps(rows, indent=2) + "\n")
