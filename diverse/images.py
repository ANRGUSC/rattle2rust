"""Build the frozen cohort. Each decoded instruction is checked again by Lean."""

import sys, hashlib, json, csv, contextlib
from pathlib import Path
from r2r.front import demand, parse
from r2r.build import build, code, vectors, qemu, emulate
from r2r.proof import ROOT, prepare, produce
from r2r.contract_study import run_lean
from r2r.grammar import grammar

HERE = ROOT / "diverse"
OUT = ROOT / "build/div"
DATA = list(csv.DictReader((HERE / "benchmark.tsv").open(), delimiter="\t"))
GROUPS = list(dict.fromkeys(row["category"] for row in DATA))
ARCHS = ["rv32im", "rv32imc"]


def functions(group):
    text = (HERE / "src" / (group + ".rt")).read_text()
    fs = [f for f in parse(text) if f.name.startswith("app_")]
    demand(
        [f.name for f in fs]
        == ["app_" + r["id"] for r in DATA if r["category"] == group],
        "frozen cohort mismatch",
    )
    return fs


def path(group, f, a):
    return OUT / group / (f.name + "_" + a + ".elf")


def offsets(raw):
    out = []
    i = 0
    while i < len(raw):
        out.append(i)
        i += 4 if raw[i] & 3 == 3 else 2
    demand(i == len(raw), "instruction alignment")
    return out


@contextlib.contextmanager
def batch_decode(lift, files):
    cache = {}
    original = lift.decode_words
    for a in ARCHS:
        drv = "tools/DecodeC.lean" if a.endswith("c") else "tools/Decode.lean"
        words = set()
        for arch, elf in files:
            if arch != a:
                continue
            _, raw = code(elf)
            at = offsets(raw)
            words.update(
                str(int.from_bytes(raw[i:j], "little"))
                for i, j in zip(at, at[1:] + [len(raw)])
            )
        cache[drv] = dict(zip(words, original(list(words), drv), strict=True))
    try:
        lift.decode_words = lambda ws, d: (cache[d][w] for w in ws)
        yield
    finally:
        lift.decode_words = original


def certify(group, lift):
    fs = functions(group)
    files = [(a, path(group, f, a)) for f in fs for a in ARCHS]
    rows = []
    with batch_decode(lift, files):
        for a in ARCHS:
            modules = ["import RV2Lean.Rules"]
            goals = []
            for f in fs:
                elf = path(group, f, a)
                base, raw = code(elf)
                at = offsets(raw)
                prog = lift.decode(raw, base, at if a.endswith("c") else None)
                ops = [
                    (pc, ins.op, *ins.args) for pc, ins in zip(at, prog, strict=True)
                ]
                tag = "Kernel_" + f.name + "_" + a
                source = lift.generate(elf.read_bytes(), tag, state_only=True)
                sha = hashlib.sha256(elf.read_bytes()).hexdigest()
                demand(sha in source, "missing ELF digest")
                goals.append(tag + ".correspondence")
                modules.append(
                    source.replace("import RV2Lean.Rules", "")
                    + "\n#print axioms "
                    + goals[-1]
                )
                rows.append(
                    dict(id=f.name[4:], arch=a, elf=sha, text=raw.hex(), ops=ops)
                )
            mod = OUT / group / (a + ".lean")
            mod.write_text("\n".join(modules))
        (OUT / group / "decode.json").write_text(json.dumps(rows))
    for a in ARCHS:
        goals = ["Kernel_" + f.name + "_" + a + ".correspondence" for f in fs]
        print(group, a, run_lean(OUT / group / (a + ".lean"), goals), flush=True)


def run(group):
    report = []
    for f in functions(group):
        cases = vectors(f, 96)
        for a in ARCHS:
            elf = path(group, f, a)
            report.append(
                dict(
                    id=f.name[4:],
                    arch=a,
                    elf=hashlib.sha256(elf.read_bytes()).hexdigest(),
                    unicorn=emulate(elf, cases),
                    qemu=qemu(elf, cases, a),
                )
            )
    (OUT / group / "runs.json").write_text(json.dumps(report))
    print(group, len(report), "images executed", flush=True)


if __name__ == "__main__":
    stage = sys.argv[1]
    if stage == "prove":
        lift = prepare()
    for group in sys.argv[2:] or GROUPS:
        if stage == "build":
            for a in ARCHS:
                build(functions(group), OUT / group, a)
        elif stage == "run":
            run(group)
        elif stage == "prove":
            certify(group, lift)
        elif stage == "grammar":
            print(
                group,
                grammar(
                    (HERE / "src" / (group + ".rt")).read_text(),
                    OUT / group / "grammar",
                ),
                flush=True,
            )
        else:
            raise ValueError(stage)
