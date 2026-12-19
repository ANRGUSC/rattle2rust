"""Write or inspect a replay bundle. Inspection checks consistency, not proof validity."""

from images import ARCHS, GROUPS, HERE, OUT, functions, demand
from binding import bind, inputs
from provenance import frozen
from r2r.proof import audit
from r2r.rust import rust
import json, sys, zipfile, re, hashlib

bundle = HERE / "certificates.zip"
results = HERE / "results.json"


def files():
    for g in GROUPS:
        for name in ("program.rs", "solver.json", "decode.json", "runs.json"):
            yield g + "/" + name
        for a in ARCHS:
            for suffix in (".lean", ".audit"):
                yield g + "/" + a + suffix
            for f in functions(g):
                yield g + "/" + f.name + "_" + a + ".elf"


def inspect(root):
    frozen()
    rows = []
    for g in GROUPS:
        folder = root / g
        fs = functions(g)
        demand((folder / "program.rs").read_text() == rust(fs), g + " Rust")
        check = json.loads((folder / "solver.json").read_text())
        demand(check["inputs"] == inputs(g), g + " stale solver inputs")
        demand(
            [r["id"] for r in check["results"]] == [f.name[4:] for f in fs],
            g + " coverage",
        )

        def index(name):
            data = json.loads((folder / name).read_text())
            by_key = {(r["id"], r["arch"]): r for r in data}
            demand(len(by_key) == len(data) == 2 * len(fs), g + " image count")
            return by_key

        ops = index("decode.json")
        runs = index("runs.json")
        for a in ARCHS:
            source = (folder / (a + ".lean")).read_text()
            demand(
                not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", source),
                g + " placeholder",
            )
            goals = []
            for f, result in zip(fs, check["results"], strict=True):
                k = f.name[4:]
                demand(result["port"] == result[a] == "unsat", k + " solver")
                row = ops[k, a]
                run = runs[k, a]
                elf = folder / (f.name + "_" + a + ".elf")
                goals.append(bind(elf, row, source))
                demand(
                    row["elf"] == run["elf"] and run["qemu"] == run["unicorn"] == 96,
                    k + " executions",
                )
                rows.append(
                    dict(
                        category=g,
                        id=k,
                        target=a,
                        sha256=row["elf"],
                        instructions=len(row["ops"]),
                        text_bytes=len(row["text"]) // 2,
                        lean=goals[-1],
                        contract=result["port"],
                        machine=result[a],
                        qemu=run["qemu"],
                        unicorn=run["unicorn"],
                    )
                )
            audit((folder / (a + ".audit")).read_text(), goals)
    demand(len(rows) == 200, "incomplete")
    return rows


def check_archive():
    with zipfile.ZipFile(bundle) as z:
        demand(sorted(z.namelist()) == sorted(files()), "unexpected bundle members")
        rows = inspect(zipfile.Path(z))
    demand(
        json.loads(results.read_text())
        == dict(
            archive_sha256=hashlib.sha256(bundle.read_bytes()).hexdigest(), images=rows
        ),
        "stale report",
    )
    for a in ARCHS:
        group = [r for r in rows if r["target"] == a]
        print(
            a,
            len(group),
            "images",
            sum(r["text_bytes"] for r in group),
            "bytes",
            sum(r["qemu"] for r in group),
            "cases per emulator",
        )


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        rows = inspect(OUT)
        with zipfile.ZipFile(bundle, "w") as z:
            for name in sorted(files()):
                z.writestr(
                    zipfile.ZipInfo(name),
                    (OUT / name).read_bytes(),
                    compress_type=zipfile.ZIP_DEFLATED,
                    compresslevel=9,
                )
        results.write_text(
            json.dumps(
                dict(
                    archive_sha256=hashlib.sha256(bundle.read_bytes()).hexdigest(),
                    images=rows,
                ),
                indent=2,
            )
            + "\n"
        )
    check_archive()
