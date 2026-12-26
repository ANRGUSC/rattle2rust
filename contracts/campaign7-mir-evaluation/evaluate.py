"""Measure the pinned real Rattle compiler and existing typed MIR adapter.

This does not certify source-to-MIR compilation or ELF behavior; those are
separate metrics. No benchmark source or adapter changes are made here.
"""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
MIR = ROOT / "frontends/campaign6-mir"
ROSTER = ROOT / "contracts/campaign6-evaluation/roster.json"
sys.path.insert(0, str(MIR))
from build_interfaces import build_interfaces, COMPILER_SHA
from extract import bind, lean_module, Rejected, PIN, DECODER_PIN
from replay import verify_decoder
from rattlec.mir import stages
from rattlec.mir_codec import decode, MirError

IMPLEMENTATION = [
    Path(__file__).resolve(),
    MIR / "Mir.lean", MIR / "Structured.lean", MIR / "extract.py",
    MIR / "build_interfaces.py", MIR / "replay.py",
]
FOUNDATIONAL = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def load(path):
    return json.loads(path.read_text())


def ensure(ok, why):
    if not ok:
        raise RuntimeError(why)


def inputs():
    subprocess.run([sys.executable, str(ROSTER.with_name("freeze.py")), "--check"], check=True)
    data = load(ROSTER)
    ensure(len(data["programs"]) == 100, "wrong number of roster entries")
    ensure(len({p["id"] for p in data["programs"]}) == 100, "duplicate IDs")
    for path, digest in data["source_sha256"].items():
        ensure(sha(ROOT / path) == digest, "source drift: " + path)
    return data


def implementation():
    return {str(p.relative_to(ROOT)): sha(p) for p in IMPLEMENTATION}


def lean_check(lean, out, source, module=False):
    argv = [lean, "-DwarningAsError=true"]
    if module:
        argv += ["-o", str(out / (source.stem + ".olean"))]
    p = subprocess.run(argv + [str(source)], env=dict(os.environ, LEAN_PATH=str(out)),
                       cwd=out, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=120, check=False)
    log = out / (source.stem + ".audit")
    log.write_text(p.stdout)
    return p.returncode, p.stdout


def foundational(log, name):
    prefix = f"'{name}' depends on axioms: ["
    lines = [line for line in log.splitlines() if line.startswith(prefix)]
    if len(lines) != 1 or not lines[0].endswith("]"):
        return False
    actual = set(lines[0][len(prefix):-1].split(", "))
    return actual <= FOUNDATIONAL


def evaluate(phase, out, root, lean):
    roster = inputs()
    pins = {"roster_sha256": sha(ROSTER), "implementation": implementation(),
            "compiler_sha256": COMPILER_SHA, "upstream_pin": PIN, "decoder_pin": DECODER_PIN}
    verify_decoder()
    if phase == "development":
        out.mkdir(parents=True, exist_ok=False)
        binary = build_interfaces(root)
        save(out / "pins.json", pins)
        # Compile six original source modules, rather than cherry-picking
        # functions or rewriting the source into an easier fragment.
        modules = {}
        for relative, expected in sorted(roster["source_sha256"].items()):
            source = ROOT / relative
            work = out / source.stem
            work.mkdir()
            snapshot = work / "source.rt"
            snapshot.write_bytes(source.read_bytes())
            cmd = stages(root, binary, snapshot, work)[0]
            result = subprocess.run(cmd, cwd=root, timeout=90, check=False, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (work / "compiler.log").write_text(result.stdout)
            if result.returncode:
                modules[relative] = {"status": "compiler-rejected", "exit": result.returncode,
                                     "diagnostic": result.stdout.replace(str(snapshot), relative)}
                continue
            ensure(sha(work / "source.rt") == expected, "compiler source drift")
            artifact = work / "crate.rtb"
            try:
                payload = decode(artifact.read_bytes())
            except MirError as exc:
                modules[relative] = {"status": "decoder-rejected", "error": str(exc),
                                     "artifact_sha256": sha(artifact)}
                continue
            modules[relative] = {"status": "export-decoded", "artifact_sha256": sha(artifact),
                                 "function_count": sum(f["has_body"] for f in payload["functions"])}
        save(out / "modules.json", modules)
        for name in ("Mir", "Structured"):
            source = out / (name + ".lean")
            source.write_bytes((MIR / source.name).read_bytes())
            rc, log = lean_check(lean, out, source, module=True)
            ensure(rc == 0 and "sorryAx" not in log, "base kernel failed: " + name)
    else:
        ensure(load(out / "pins.json") == pins, "evaluation implementation changed since development")
        dev = load(out / "development.json")
        ensure(len(dev["rows"]) == 80 and dev["pins"] == pins, "development report missing or stale")
        ensure({p["id"] for p in dev["rows"]} == {p["id"] for p in roster["programs"]
                if p["split"] == "development"}, "wrong development report")
        modules = load(out / "modules.json")

    rows = []
    for p in roster["programs"]:
        if p["split"] != phase:
            continue
        row = {key: p[key] for key in ("id", "category", "symbol", "split", "source")}
        module = modules[p["source"]]
        row["compiler_status"] = module["status"]
        row["body_status"] = "not-run"
        row["adapter_status"] = "not-run"
        row["normalization_status"] = "not-run"
        rows.append(row)
        if module["status"] != "export-decoded":
            continue
        work = out / Path(p["source"]).stem
        body = work / "crate.rtb"
        ensure(sha(body) == module["artifact_sha256"], "bodies artifact drift")
        functions = decode(body.read_bytes())["functions"]
        name = "rattle_preview::" + p["symbol"]
        matches = [f for f in functions if f["name"] == name and f["has_body"]]
        if len(matches) != 1:
            row["body_status"] = "missing-or-ambiguous"
            continue
        row["body_status"] = "present"
        row["function_id"] = matches[0]["id"]
        try:
            manifest, code = bind(work / "source.rt", body, name)
        except Rejected as exc:
            row["adapter_status"] = "rejected"
            row["reason"] = str(exc)
            continue
        row["adapter_status"] = "accepted"
        suffix = "Eval" + str(roster["programs"].index(p))
        path = out / (suffix + ".lean")
        path.write_text(lean_module(manifest, code, suffix))
        save(out / (suffix + ".manifest.json"), manifest)
        rc, log = lean_check(lean, out, path)
        namespace = "Campaign6.Mir.Fixture" + suffix
        if rc == 0 and "sorryAx" not in log and all(
                foundational(log, namespace + "." + theorem)
                for theorem in ("structured_normalized", "normalized")):
            row["normalization_status"] = "kernel-checked"
        else:
            row["normalization_status"] = "kernel-rejected"
            row["reason"] = "See " + suffix + ".audit"
        row["manifest_sha256"] = sha(out / (suffix + ".manifest.json"))
    ensure(len(rows) == (80 if phase == "development" else 20), "incomplete split")
    result = {"pins": pins, "phase": phase, "modules": modules, "rows": rows}
    save(out / (phase + ".json"), result)
    for key in ("compiler_status", "body_status", "adapter_status", "normalization_status"):
        print(phase, key, dict(collections.Counter(row[key] for row in rows)), flush=True)
    if phase == "held-out":
        all_rows = dev["rows"] + rows
        ensure(len({row["id"] for row in all_rows}) == 100, "incomplete corpus")
        save(out / "report.json", {"pins": pins, "modules": modules, "rows": all_rows})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["development", "held-out"])
    parser.add_argument("out", type=Path)
    parser.add_argument("--rattle-root", type=Path, required=True)
    parser.add_argument("--lean", default=os.getenv("LEAN", "lean"))
    args = parser.parse_args()
    evaluate(args.phase, args.out.resolve(), args.rattle_root.resolve(), args.lean)
