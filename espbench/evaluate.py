"""One-shot held-family evaluation. See HOLDOUT.md before use."""

import concurrent.futures, hashlib, json, subprocess, sys, urllib.request
from pathlib import Path
from replay import record, compare, demand, ROOT
from fetch import manifest

HERE = ROOT / "held"
FOLDER = ROOT.parent / "build/espbench-held"
rows = {Path(r["path"]).stem: r for r in manifest["programs"] if r["split"] == "held"}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def base():
    files = [
        *ROOT.glob("*.py"),
        *ROOT.glob("*.hpp"),
        *ROOT.glob("*.rs"),
        ROOT / "programs.json",
        ROOT / "HOLDOUT.md",
        ROOT.parent / "pins.env",
        *(ROOT.parent / "r2r").glob("*.py"),
    ]
    return {str(p.relative_to(ROOT.parent)): digest(p) for p in sorted(files)}


def inputs():
    return {
        p.name: digest(p)
        for p in sorted(HERE.iterdir())
        if p.suffix in (".rt", ".hpp", ".inc")
    }


def source(name):
    r = rows[name]
    p = FOLDER / name / (name + ".ino")
    p.parent.mkdir(parents=True, exist_ok=True)
    if not p.exists():
        url = (
            "https://raw.githubusercontent.com/"
            + manifest["repo"]
            + "/"
            + manifest["revision"]
            + "/"
            + r["path"]
        )
        data = urllib.request.urlopen(url, timeout=45).read()
        demand(
            hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            == r["blob"],
            "blob mismatch",
        )
        p.write_bytes(data)
    b = p.read_bytes()
    demand(
        hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest() == r["blob"],
        "cache mismatch",
    )
    return p


def reference(name):
    p = source(name)
    folder = p.parent
    # SDK declarations live in each fixture. Header stubs only satisfy includes.
    import re

    for header in re.findall(
        r'^\s*#include\s*[<"]([\w./-]+\.h)[>"]', p.read_text(), re.M
    ):
        if header in (
            "time.h",
            "stdio.h",
            "stdint.h",
            "string.h",
            "math.h",
            "stdlib.h",
            "sys/time.h",
        ):
            continue
        dest = (folder / header).resolve()
        demand(dest.is_relative_to(folder.resolve()), "invalid include")
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_text("")
    fixture = HERE / (name + ".hpp")
    (folder / "original.cpp").write_text(
        f'#include "device.hpp"\n#include "{fixture}"\n#include "{p}"\n#include "{HERE/(name+".inc")}"\n'
    )
    return record(folder, name, rows[name]["blob"])


def save(p, data):
    with p.open("x") as out:
        out.write(json.dumps(data, indent=2) + "\n")


def main():
    demand(len(rows) == 20, "split changed")
    demand(
        base() == json.loads((ROOT / "frozen.json").read_text()), "shared code changed"
    )
    command, *names = sys.argv[1:]
    if command == "fetch":
        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            for p in pool.map(source, sorted(rows)):
                print(p.name)
    elif command == "reference":
        for name in names or sorted(rows):
            print(reference(name)[1])
    elif command == "lock":
        demand(
            all(
                (HERE / (n + s)).is_file()
                for n in rows
                for s in (".rt", ".hpp", ".inc")
            ),
            "incomplete fixtures",
        )
        save(HERE / "inputs.json", inputs())
    elif command == "score":
        demand(
            not names and inputs() == json.loads((HERE / "inputs.json").read_text()),
            "inputs changed",
        )
        out = HERE / "results.json"
        demand(not out.exists(), "use a clean checkout to reproduce")
        reports = []
        for name in sorted(rows):
            report = dict(sketch=name, blob=rows[name]["blob"])
            try:
                folder, report = reference(name)
                compare(folder, report, (HERE / (name + ".rt")).read_text())
            except Exception as err:
                report["error"] = type(err).__name__
                print(name, err, file=sys.stderr)
            reports.append(report)
        save(out, reports)
    else:
        raise SystemExit("expected fetch, reference, lock or score")


if __name__ == "__main__":
    main()
