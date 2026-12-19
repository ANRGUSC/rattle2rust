"""Inspect actual kernel statements for every exported RV2Lean correspondence proof."""

import hashlib
import json
from pathlib import Path
import re
import subprocess

targets = Path("names").read_text().splitlines()
if not targets or len(set(targets)) != len(targets):
    raise ValueError("Repeated or missing benchmark targets")
lean = " ".join(Path("lean.log").read_text().split())
mapping = {}
for line in Path("out/draft/App.jsonl").read_text().splitlines():
    entry = json.loads(line)
    name = entry.get("lean")
    if name in targets:
        if name in mapping or entry["kind"] != "thm":
            raise ValueError(f"Unexpected draft for {name}")
        if f"'{name}' depends on axioms: [propext, Quot.sound]" not in lean:
            raise ValueError(f"Unexpected source axioms for {name}")
        mapping[name] = "ml.App." + entry["name"]
if set(targets) != mapping.keys() or len(set(mapping.values())) != len(targets):
    raise ValueError("Every target must map to a unique AnTT theorem")

command = [
    "antt-core",
    "--kernel",
    "both",
    "--allow-native-ext",
    "nat",
    "--allow-axioms",
    "Prim.Axiom.lem,Prim.Axiom.ac,ml.Base.Choice.eps",
    "--step-limit",
    "500000000",
    "--hashes",
    *(part for name in targets for part in ("--show", mapping[name])),
    "cache",
]
# Full dependency lists are large and shared. Retain each statement hash and axiom record.
with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as process:
    lines = [
        line
        for line in process.stdout
        if line.startswith(
            (
                "kernel: ",
                "checked: ",
                "-- content hash of the statement of ",
                "-- it rests on ",
                "passed",
            )
        )
    ]
log = "".join(lines)
Path("kernel.log").write_text(log)
if (
    process.returncode
    or not log.endswith("passed\n")
    or not all("kernel: " + k in log.splitlines() for k in ("new", "proved"))
):
    raise ValueError("Combined image replay failed")
hashes = {}
for name in targets:
    pattern = (
        rf'^-- content hash of the statement of "{re.escape(mapping[name])}": ([0-9a-f]{{64}}); 0 level parameters\n'
        r'-- it rests on .*axioms: "Prim.Axiom.lem"$'
    )
    match = re.search(pattern, log, re.M)
    if not match:
        raise ValueError(f"Unexpected kernel result for {name}")
    hashes[name] = match[1]
payload = json.dumps(hashes, sort_keys=True, indent=2) + "\n"
Path("image-statements.json").write_text(payload)
digest = hashlib.sha256(payload.encode()).hexdigest()
expected = {
    194: "b11d39c989d80ebe41a597d83b2b57c4ce85def98d4bcab6580618c5f0603c98",
    6: "1c795cd8eeb97c68bd7b7ab58fa70e3a45bd5eaa8986bf52cbee10b212248415",
}
if expected.get(len(hashes)) != digest:
    raise ValueError("Changed image statement manifest")
print(
    f"Verified {len(hashes)} translated RV2Lean machine theorems, statement manifest SHA-256 {digest}"
)
