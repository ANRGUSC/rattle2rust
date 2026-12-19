"""Compare exported AnTT clauses with Rattle2Rust's portable Lean evaluator."""

import argparse
import json
import os
import re
from pathlib import Path
from types import SimpleNamespace

from contracts.lean import LANGUAGE, declarations
from frontends.rattle.contracts import elaborate
from r2r.front import parse

ROOT = Path(__file__).resolve().parents[1]
PRELUDE = """from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌≤◌
from std.Bool use Bool, cond, false, not, true
from native.Bool use eqb, ltb, leb
from std.Path use ◌≡◌
from std.Logic use ◌↔◌
"""


def frozen():
    manifest = json.loads((ROOT / "evidence/contracts/contracts.json").read_text())
    types = {"nat": "u32", "bool": "bool"}
    items = []
    for row in manifest["contracts"]:
        c = row["contract"]
        fn = SimpleNamespace(
            name=row["name"],
            args=dict(zip(row["arguments"], map(types.get, c["inputs"]), strict=True)),
            ret=types[c["result"]],
            clauses=[(k, "", v) for k, v in row["clauses"]],
        )
        src = "\n".join(k + " { " + v + " }" for k, v in row["clauses"])
        b = elaborate(fn, src, c["mode"])
        if b.contract.record() != c:
            raise ValueError("contract manifest drift")
        items.append(b)
    if len({b.name for b in items}) != len(items) or len(items) != 14:
        raise ValueError("unexpected cohort")
    return items


def project(items):
    lines = [PRELUDE]
    for b in items:
        if not re.fullmatch("[a-zA-Z][a-zA-Z0-9_]*", b.name):
            raise ValueError("unsupported identifier")
        for key, kind in (("domain", "requires"), ("relation", "ensures")):
            types = list(b.contract.inputs)
            names = list(b.args)
            if kind == "ensures":
                types.insert(0, b.contract.result)
                names.insert(0, "result")
            sig = " → ".join(
                [*("ℕ" if t.value == "nat" else "Bool" for t in types), "Type 0"]
            )
            expr = " × ".join("(" + s + ")" for s in b.raw(kind)) or "true ≡ true"
            name = b.name + "_" + key
            lines += [
                f"abbrev pub {name} : {sig}",
                f"{name} {' '.join(names)} = {expr}",
                "",
            ]
    return "\n".join(lines)


def compare(items, source):
    from antt2lean.translate import ident

    lines = [source, LANGUAGE.read_text(), "namespace Bridge"]
    goals = []
    for b in items:
        lines.append(declarations(b.name, b.contract))
        for side in ("domain", "relation"):
            key = b.name + "_" + side
            variables = [f"arg{i}" for i in range(len(b.args))]
            if side == "relation":
                variables.insert(0, "result")
            names = " ".join(variables)
            target = "Antt." + ident("bridge." + key)
            goal = key + "_agrees"
            goals.append("Bridge." + goal)
            binders = ("∀ " + names + ", ") if names else ""
            lines.append(
                f"""theorem {goal} : {binders}{target} {names} ↔ {key} {names} := by
  intros
  rw [{key}_reflects]
  simp [{target}, {key}_tree, holds, number, flagValue, Portable.not, eqb]
#print axioms {goal}
"""
            )
    return "\n".join([*lines, "end Bridge", ""]), goals


def main(argv=None):
    p = argparse.ArgumentParser(prog="rattle2rust antt2lean")
    p.add_argument(
        "file",
        type=Path,
        nargs="?",
        help="one scalar .rt function (default: archived study)",
    )
    p.add_argument("--out", type=Path, default=ROOT / "build/antt2lean")
    p.add_argument(
        "--both", action="store_true", help="also recheck with both AnTT kernels"
    )
    args = p.parse_args(argv)
    try:
        from antt2lean.source import module
        from antt2lean.translate import translate
        from antt2lean.check import audit, check_file, ALLOWED
    except ImportError as exc:
        raise RuntimeError(
            "Install the optional antt2lean dependency (see docs/antt2lean.md)"
        ) from exc
    if args.file:
        text = args.file.read_text()
        fs = parse(text)
        if len(fs) != 1:
            raise ValueError("expected one Rattle function")
        fn = fs[0]
        if not any(k == "ensures" for k, _, _ in fn.clauses):
            raise ValueError("an explicit postcondition is required")
        items = [elaborate(fn, text, "total" if "total" in fn.attrs else "partial")]
    else:
        items = frozen()
    out = args.out
    out.mkdir(exist_ok=True, parents=True)
    report = out / "report.json"
    report.unlink(missing_ok=True)
    src = project(items)
    (out / "Lib.antt").write_text(src)
    root = Path(os.environ.get("RATTLE_DIR", ROOT.parent / "rattle")) / "antt"
    e = module(src, root, both=args.both, name="bridge")
    names = [
        "bridge." + b.name + "_" + s for b in items for s in ("domain", "relation")
    ]
    source, results = translate(e, names)
    if any(r["status"] != "definition" for r in results):
        raise ValueError(str([r for r in results if r["status"] != "definition"]))
    final, goals = compare(items, source)
    dest = out / "Contracts.lean"
    dest.write_text(final)
    ds = check_file(dest)
    errors = [d["data"] for d in ds if d["severity"] == "error"]
    if errors:
        raise ValueError(str(errors[:3]))
    deps = audit(ds)
    if any(g not in deps or set(deps[g]) - ALLOWED for g in goals):
        raise ValueError("failed Lean axiom audit")
    report.write_text(
        json.dumps(
            dict(
                export_sha256=e.digest,
                both=args.both,
                declarations=results,
                equivalences={g: deps[g] for g in goals},
            ),
            indent=2,
        )
        + "\n"
    )
    print(f"{len(goals)} predicate equivalences checked in Lean. {report}")


if __name__ == "__main__":
    main()
