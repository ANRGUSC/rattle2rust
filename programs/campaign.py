"""Audit the 200 frozen sketches and join the original published evidence by identity."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
REV = "ac961f671abd5ae1da0a15fd4bee71ed807c2cf3"
FROZEN = {
    "espbench/programs.json": "60e4b2df44407c3c43cdd9a68649512463edc97e6d1d42b4a738646f8b3affb2",
    "programs/frozen.json": "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def manifest(root, name):
    data = (root / name).read_bytes()
    require(sha256(data).hexdigest() == FROZEN[name], f"changed cohort: {name}")
    m = json.loads(data)
    require(m["repo"] == "espressif/arduino-esp32" and m["revision"] == REV, "different SDK")
    require(Counter(r["split"] for r in m["programs"]) == {"dev": 80, "held": 20}, "split")
    return m["programs"]


def audit(root):
    first, second = (manifest(root, path) for path in FROZEN)
    for key in ("path", "blob"):
        require(len({r[key] for r in first + second}) == 200, "duplicate " + key)
    comparisons = {}
    for split, path in [("dev", "espbench/results.json"), ("held", "espbench/held/results.json")]:
        for row in json.loads((root / path).read_bytes()):
            require(row["blob"] not in comparisons, "duplicate comparison")
            require(row["rv32im"] == row["rv32imc"] == "pass", "target comparison failed")
            comparisons[row["blob"]] = split, row
    results = []
    for i, row in enumerate(first, 1):
        match = comparisons.pop(row["blob"], None)
        if match:
            require(row["split"] == match[0], "different reference partition")
        else:
            require(i == 30 and row["path"].endswith("/Prefs2Struct.ino"), "missing comparison")
        results.append(dict(cohort=1, index=i, **row, evidence=match[1] if match else
                            {"restricted_reference": "size error only"}))
    require(not comparisons, "foreign sketch result")
    ledger = (root / "programs/LEDGER.md").read_text().splitlines()
    rows = [[v.strip() for v in line.split("|")[1:-1]] for line in ledger
            if line.startswith("| ") and line.split("|")[1].strip().isdigit()]
    for i, (row, fields) in enumerate(zip(second, rows, strict=True), 1):
        require(fields[:3] == [str(i), row["split"], Path(row["path"]).stem], f"ledger row {i}")
        require(fields[9] == ("3 + 1 prefix" if i == 73 else "4"), "review changed profile evidence")
        results.append(dict(cohort=2, index=i, **row, empty_control=i == 9,
                            evidence=dict(original_c3_build=fields[3], typed_blocks=int(fields[8]),
                                          complete_profiles=3 if i == 73 else 4,
                                          prefix_profiles=int(i == 73), lean=fields[11])))
    return dict(schema=1, upstream=REV, hashes=FROZEN, records=results,
                scope="Frozen comparison evidence only. No unrestricted L4 or physical promotion.")


if __name__ == "__main__":
    report = audit(ROOT)
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(json.dumps(report, indent=2) + "\n")
    print("Checked 200 distinct sketches, 99 paired target matches, 399 complete profiles and one prefix.")
