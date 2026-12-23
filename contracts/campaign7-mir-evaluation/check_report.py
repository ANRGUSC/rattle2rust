"""Fail CI if a fresh run misreports or drifts from the initial frozen evaluation."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def load(p):
    return json.loads(Path(p).read_text())


def project(report):
    fields = ("id", "split", "category", "source", "symbol", "compiler_status",
              "body_status", "adapter_status", "normalization_status", "function_id",
              "manifest_sha256", "reason")
    return {
        "pins": report["pins"],
        "modules": {k: {f: v[f] for f in ("status", "artifact_sha256", "function_count", "exit")
                        if f in v} for k, v in report["modules"].items()},
        "rows": [{k: row[k] for k in fields if k in row}
                 for row in report["rows"]],
    }


def main():
    expected = load(HERE / "evidence/report.json")
    actual = load(sys.argv[1])
    roster = load(HERE.parent / "campaign6-evaluation/roster.json")
    entries = {(r["id"], r["split"], r["category"], r["source"], r["symbol"])
               for r in roster["programs"]}
    rows = actual["rows"]
    if len(rows) != 100 or len({r["id"] for r in rows}) != 100 or entries != {
            (r["id"], r["split"], r["category"], r["source"], r["symbol"]) for r in rows}:
        raise ValueError("missing, substituted or duplicated roster programs")
    for r in rows:
        if r["normalization_status"] == "kernel-checked" and not (
                r["compiler_status"] == "export-decoded" and r["body_status"] == "present"
                and r["adapter_status"] == "accepted" and r.get("manifest_sha256", "reason")):
            raise ValueError("impossible proof status for " + r["id"])
    if project(expected) != project(actual):
        raise ValueError("fresh result drifted from frozen first evaluation; inspect the artifacts")
    print("Fresh 100-program report matches initial compiler/MIR results")


if __name__ == "__main__":
    main()
