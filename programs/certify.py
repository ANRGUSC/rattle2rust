"""Create and check a finite closure certificate for every generated graph."""

import json, os, sys, subprocess
from lift import ROOT, lift


def main(split):
    out = ROOT / "build/control" / split
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run(
        ["lean", "-o", out / "Closure.olean", "programs/Closure.lean"],
        env=env,
        cwd=ROOT,
        check=True,
    )
    entries = []
    coverage = json.loads((out / "coverage.json").read_text())
    if len(coverage) != {"dev": 80, "held": 20}[split]:
        raise ValueError("incomplete")
    for r in coverage:
        d = out / r["name"]
        g = json.loads((d / "graph.json").read_text())
        edges = [dict(yes=0, no=0)] + [
            dict(yes=n["yes"], no=n["no"]) for n in g["nodes"][1:]
        ]
        obj = dict(**lift((d / "program.rt").read_bytes()), edges=edges)
        path = d / "proof.json"
        path.write_text(json.dumps(obj, separators=(",", ":")))
        entries.append(f'(include_str "{r["name"]}/proof.json")')
    code = (
        "import Closure\nopen Embedded\nset_option maxRecDepth 8192\ndef inputs : List String := [\n"
        + ",\n".join(entries)
        + "]\n"
    )
    code += """
theorem validated : inputs.all certify = true := by native_decide
theorem suite : ∀ s ∈ inputs, Agreement s := by
  intro s hs
  exact sound s (List.all_eq_true.mp validated s hs)
#print axioms suite
"""
    (out / "Suite.lean").write_text(code)
    subprocess.run(["lean", "-s", "524288", out / "Suite.lean"], cwd=out, env=env, check=True)


if __name__ == "__main__":
    main(sys.argv[1])
