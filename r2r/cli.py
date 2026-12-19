import argparse, json, os, sys
from pathlib import Path
from dataclasses import asdict
from .bench import benchmark, TARGETS
from .build import build, emulate, qemu, vectors
from .front import parse, demand
from .rust import rust
from .proof import verify, prepare
from .grammar import grammar
from .model import Model, attempt


def main():
    if sys.argv[1:2] == ["antt2lean"]:
        from .antt_bridge import main as bridge

        return bridge(sys.argv[2:])

    if sys.argv[1:2] == ["contracts"]:
        from .contract_study import main as study

        return study(sys.argv[2:])

    p = argparse.ArgumentParser(prog="rattle2rust")
    p.add_argument(
        "action",
        choices=[
            "translate",
            "program",
            "contracts",
            "antt2lean",
            "build",
            "test",
            "verify",
            "benchmark",
            "grammar",
            "ir",
            "assist",
        ],
    )
    p.add_argument("file", type=Path, nargs="?")
    p.add_argument("--target", choices=TARGETS, default="rv32im")
    p.add_argument("--out", type=Path)
    p.add_argument(
        "--split", choices=["dev", "external", "held", "challenge"], default="dev"
    )
    p.add_argument("--limit", type=int, default=0)
    p.add_argument("--proofs", type=int, default=0)
    p.add_argument("--qemu", action="store_true")
    p.add_argument("--arm", choices=list("ABCDE"), default="D")
    p.add_argument("--replay", type=Path)
    p.add_argument("--record", type=Path)
    p.add_argument(
        "--c-abi", action="store_true", help="link a program as a static C library"
    )
    a = p.parse_args()
    if a.c_abi and a.action != "program":
        p.error("--c-abi needs program")
    out = a.out or Path("build") / (a.file.stem if a.file else a.split)
    if a.action == "benchmark":
        data = benchmark(out, a.split, a.limit, a.proofs, 16 if a.qemu else 0)
        rows = data["rows"]
        print(
            json.dumps(
                {
                    "attempted": len(rows),
                    "translated": sum(r["translated"] for r in rows),
                    "dual_target": sum(
                        all(r.get(t, {}).get("passed") for t in TARGETS) for r in rows
                    ),
                    "results": str(out / "results.json"),
                }
            )
        )
        return
    if not a.file:
        p.error("expected a Rattle source file")
    src = a.file.read_text()
    if a.action == "program":
        from .program import compile_program, export_c

        lib = compile_program(src, out, a.target)
        print(export_c(lib, out, a.target) if a.c_abi else lib)
        return
    if a.action == "grammar":
        print(grammar(src, out / "grammar"))
        return
    fs = parse(src)
    if a.action == "ir":
        print(json.dumps([asdict(f) for f in fs], indent=2, ensure_ascii=False))
        return
    if a.action == "translate":
        print(rust(fs), end="")
        return
    if a.action == "assist":
        demand(len(fs) == 1, "assistance accepts one scalar function")
        records = {}
        model = Model(json.loads(a.replay.read_text()) if a.replay else None, records)
        try:
            print(attempt(fs[0], a.arm, model, out, a.target)["rust"], end="")
        finally:
            if a.record:
                a.record.write_text(json.dumps(records, indent=2) + "\n")
        return
    files = build(fs, out, a.target)
    lift = prepare() if a.action == "verify" else None
    failed = False
    for f in fs:
        elf = files[f.name]
        print(elf)
        if a.action == "build":
            continue
        cases = vectors(f)
        print("Unicorn passed", emulate(elf, cases))
        if a.qemu:
            print("QEMU passed", qemu(elf, cases, a.target))
        if lift:
            level = verify(f, elf, lift)
            print(f.name, level, "(source interpretation assumed)")
            failed |= level != "application"
    if failed:
        sys.exit(2)


def entry():
    try:
        main()
    except (ValueError, RuntimeError, KeyError, OSError, IndexError) as e:
        sys.exit(f"rattle2rust: {e}")


if __name__ == "__main__":
    entry()
