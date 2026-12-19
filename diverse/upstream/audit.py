"""Check saved comparisons and run negative controls on the optimized IR."""

from build import HERE, ROOT, OUT, ROWS, demand, json, hashlib, sys
from prove import prove
from tempfile import TemporaryDirectory
from pathlib import Path


def inputs():
    return {
        str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(
            [p for p in HERE.iterdir() if p.suffix in (".cpp", ".py", ".rs", ".txt")]
            + list((HERE.parent / "src").glob("*.rt"))
            + [
                HERE.parent / "check.py",
                ROOT / "r2r/semantics.py",
                ROOT / "r2r/front.py",
            ]
        )
    }


def check(data):
    checks = data["checks"]
    demand(data["inputs"] == inputs(), "replay required")
    demand(sorted(ROWS) == sorted(r["id"] for r in checks), "missing function")
    demand(
        sorted(ROWS)
        == sorted(k for used in data["sources"].values() for k in used if k in ROWS),
        "source list",
    )
    demand(
        all(r["defined"] == r["equal"] == "unsat" for r in checks), "open comparison"
    )
    print(len(checks), "source comparisons passed")


if __name__ == "__main__":
    file = HERE / "results.json"
    if sys.argv[1:] == ["--record"]:
        data = json.loads((OUT / "results.json").read_text())
        data["inputs"] = inputs()
        check(data)
        with TemporaryDirectory() as tmp:
            p = Path(tmp) / "negative.ll"
            for expression, field in [
                ("add i32 %x, 1", "equal"),
                ("add nuw i32 %x, 1", "defined"),
            ]:
                p.write_text(
                    "define i32 @ref_abs(i32 %x, i32 %y, i32 %z) {\n%r = "
                    + expression
                    + "\nret i32 %r\n}\n"
                )
                result = prove((p, "abs"))
                demand(result[field].startswith("["), "mutation survived")
        file.write_text(json.dumps(data, indent=2) + "\n")
    check(json.loads(file.read_text()))
