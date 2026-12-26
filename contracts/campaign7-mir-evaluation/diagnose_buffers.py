"""Post-hoc isolation of the one rejected original module.

Preserve every retained declaration byte-for-byte. This alternate module
layout is NOT the frozen original module evaluation or a new holdout result.
"""
import argparse
from pathlib import Path
import subprocess

from evaluate import (ROOT, MIR, inputs, sha, save, ensure, lean_check, foundational,
                      bind, lean_module, Rejected, verify_decoder, build_interfaces,
                      stages, decode, load)

FREE = (b"pub fn app_free(read: u32, write: u32) -> u32 {\n"
        b"    32.wrapping_add(read).wrapping_sub(write) & 63\n}\n")


def diagnose(out, root, lean):
    roster = inputs()
    ensure((out / "report.json").is_file(), "run both frozen splits first")
    original = ROOT / "diverse/src/buffers.rt"
    data = original.read_bytes()
    ensure(data.count(FREE) == 1, "frozen declaration mismatch")
    original_result = load(out / "report.json")
    ensure(original_result["modules"]["diverse/src/buffers.rt"]["status"] == "compiler-rejected",
           "diagnostic not applicable")
    verify_decoder()
    binary = build_interfaces(root)
    diag = out / "buffer-diagnostic"
    diag.mkdir()
    rows = []
    modules = {}
    for label, payload in [("remaining", data.replace(FREE, b"", 1)), ("free-only", FREE)]:
        work = diag / label
        work.mkdir()
        source = work / "source.rt"
        source.write_bytes(payload)
        result = subprocess.run(stages(root, binary, source, work)[0], cwd=root,
                                timeout=90, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=False)
        (work / "compiler.log").write_text(result.stdout)
        modules[label] = {"source_sha256": sha(source), "exit": result.returncode,
                          "diagnostic": result.stdout.replace(str(source), label + "/source.rt")}
        if result.returncode == 0:
            artifact = work / "crate.rtb"
            modules[label]["artifact_sha256"] = sha(artifact)
            functions = decode(artifact.read_bytes())["functions"]
        for i, p in enumerate(roster["programs"]):
            if p["category"] != "buffers" or (p["symbol"] == "app_free") != (label == "free-only"):
                continue
            row = {"id": p["id"], "symbol": p["symbol"], "split": p["split"], "module": label,
                   "compiler_status": "rejected" if result.returncode else "export-decoded",
                   "body_status": "not-run", "adapter_status": "not-run",
                   "normalization_status": "not-run"}
            rows.append(row)
            if result.returncode:
                continue
            name = "rattle_preview::" + p["symbol"]
            matches = [f for f in functions if f["name"] == name and f["has_body"]]
            ensure(len(matches) == 1, "lost source body in diagnostic: " + name)
            row["body_status"] = "present"
            try:
                manifest, code = bind(source, artifact, name)
            except Rejected as exc:
                row["adapter_status"] = "rejected"
                row["reason"] = str(exc)
                continue
            row["adapter_status"] = "accepted"
            suffix = "BufDiag" + str(i)
            generated = out / (suffix + ".lean")
            generated.write_text(lean_module(manifest, code, suffix))
            save(diag / (suffix + ".manifest.json"), manifest)
            rc, log = lean_check(lean, out, generated)
            ns = "Campaign6.Mir.Fixture" + suffix
            row["normalization_status"] = "kernel-checked" if rc == 0 and "sorryAx" not in log and all(
                foundational(log, ns + "." + theorem)
                for theorem in ("structured_normalized", "normalized")) else "kernel-rejected"
    ensure(len({row["id"] for row in rows}) == len(rows) == 16, "diagnostic omitted buffer functions")
    report = {"original_sha256": sha(original),
              "method": "post-hoc exact declaration isolation; not original benchmark",
              "modules": modules, "rows": rows}
    save(diag / "report.json", report)
    expected = load(Path(__file__).resolve().parent / "evidence/buffer-diagnostic.json")
    ensure(report == expected, "fresh buffer diagnostic differs from first report")
    from collections import Counter
    for key in ("compiler_status", "body_status", "adapter_status", "normalization_status"):
        print(key, dict(Counter(row[key] for row in rows)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--rattle-root", type=Path, required=True)
    p.add_argument("--lean", default="lean")
    a = p.parse_args()
    diagnose(a.out.resolve(), a.rattle_root.resolve(), a.lean)
