"""Generate and run the original Rattle crate MIR, including two source controls.

This exercises the front end and interpreter only. Use export.py for the verdict.
"""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from evidence import require, sha256, source_index
from export import COMPILER, REVISION, check_inputs
from smoke import graph


def controls(source):
    marker = "ensures { result ≡ Some data.now }"
    require(source.count(marker) == source.count("== data") == 1, "ambiguous mutation")
    return {
        "inverted_comparison": source.replace("== data", "!= data"),
        "stronger_precondition": source.replace(marker, "requires { level ≡ 0 }\n    " + marker),
    }


def interpret(root, compiler, out):
    check_inputs(root, compiler)
    crates = graph(root)
    out.mkdir(parents=True, exist_ok=False)
    modules = {}
    files = []
    for name, (path, deps) in crates.items():
        args = ["--crate-name", name, "--threads", "1"]
        if path.startswith("library/"):
            args.extend(["--library-crates", name])
        for dep in deps:
            args.extend(["--interface", out / (dep + ".rti")])
            args.extend(["--codegen-interface", out / (dep + ".rtc")])
        interface = out / (name + ".rti")
        types = out / (name + ".rtc")
        mir = out / (name + ".rtm")
        subprocess.run([compiler, "interface", *args, "--output", interface, "--codegen-output",
                        types, path], cwd=root, check=True)
        subprocess.run([compiler, "mir", *args, "--output", mir, path], cwd=root, check=True)
        files.append(mir)
        modules[name] = {"root": path, "dependencies": deps, "interface": sha256(interface),
                         "layouts": sha256(types), "mir": sha256(mir), "bytes": mir.stat().st_size}

    require(name == "round_trip", "program must be the last crate")

    def execute(label, source, program, expected):
        result = out / (label + ".txt")
        subprocess.run([compiler, "interpret", "--crate-name", "round_trip", "--output", result,
                        *files[:-1], program], cwd=root, check=True, timeout=180)
        outcome = result.read_text().strip()
        require(outcome == f"returned {expected}", f"{label}: {outcome}")
        return {"source": sha256(source), "mir": sha256(program), "outcome": outcome}

    original = root / path
    runs = {"original": execute("original", original, mir, 0)}
    for label, text in controls(original.read_text()).items():
        source = out / (label + ".rt")
        changed = out / (label + ".rtm")
        source.write_text(text)
        subprocess.run([compiler, "mir", *args, "--output", changed, source], cwd=root, check=True)
        stronger = label == "stronger_precondition"
        runs[label] = execute(label, source, changed, 0 if stronger else 1)
        require(runs[label]["source"] != runs["original"]["source"], "source unchanged")
        require((runs[label]["mir"] == runs["original"]["mir"]) == stronger, "unexpected MIR comparison")

    check_inputs(root, compiler)
    report = {"scope": "unproved per-crate MIR, upstream interpreter with default inputs",
              "revision": REVISION, "compiler_sha256": COMPILER, "crates": modules, "runs": runs,
              "source": source_index(root)}
    (out / "interpret.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    return runs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--out", type=Path, help="new directory to retain per-crate outputs")
    ns = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        dest = ns.out.resolve() if ns.out else Path(tmp) / "mir"
        results = interpret(ns.workspace.resolve(), ns.compiler.resolve(), dest)
    print(json.dumps(results, indent=2))
