"""Bind Lean replay theorems to the recorded RV32 observations."""

import json, os, struct, sys, subprocess, hashlib
from pathlib import Path
from lift import ROOT


def witness(out):
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-o", out / "Trace.olean", "programs/Trace.lean"],
        cwd=ROOT,
        env=env,
        check=True,
    )
    terms = []
    digests = {}
    for line in (out / "cases.jsonl").read_text().splitlines():
        obj = json.loads(line)
        name = obj["name"]
        folder = out / name
        frames = subprocess.check_output(
            ["qemu-riscv32", folder / "rv32imc"], timeout=15
        )
        if frames != subprocess.check_output(
            ["qemu-riscv32", folder / "rv32im"], timeout=15
        ):
            raise ValueError(name)
        # The RV32 harness rejects any operation or argument different from events.bin.
        if (folder / "events.bin").read_bytes() != b"".join(
            struct.pack("<4I", *v) for v in obj["trace"]
        ):
            raise ValueError(name)
        data = dict(scenario=obj, frames=list(struct.iter_unpack("<128I", frames)))
        file = folder / "witness.json"
        file.write_text(json.dumps(data, separators=(",", ":")))
        digests[name] = hashlib.sha256(file.read_bytes()).hexdigest()
        terms.append(f'(include_str "{name}/witness.json")')
    if len(terms) != 100 or len(digests) != 100:
        raise ValueError("denominator")
    code = (
        "import Trace\nopen Embedded\nset_option maxRecDepth 8192\ndef inputs : List String := [\n"
        + ",\n".join(terms)
        + "]\n"
    )
    code += """
theorem checked : inputs.all checkTrace = true := by native_decide
theorem suite : ∀ s ∈ inputs, Matches s := by
  intro s hs
  exact checkedTrace s (List.all_eq_true.mp checked s hs)
#print axioms suite
"""
    (out / "Witnesses.lean").write_text(code)
    subprocess.run(
        ["lean", "-s", "524288", out / "Witnesses.lean"], env=env, cwd=out, check=True
    )
    (out / "witnesses.json").write_text(json.dumps(digests, indent=2) + "\n")


if __name__ == "__main__":
    witness(ROOT / "build/sem")
