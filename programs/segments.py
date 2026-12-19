"""Check arbitrary composable paths through independently observed transitions."""

from lift import ROOT
from pathlib import Path
import hashlib, json, os, struct, subprocess


def main():
    base = ROOT / "build/sem"
    env = dict(os.environ, LEAN_PATH=str(base))
    subprocess.run(
        ["lean", "-o", base / "Segments.olean", "programs/Segments.lean"],
        cwd=ROOT,
        env=env,
        check=True,
    )
    terms = []
    stats = {}
    for study in ["sem", "touch", "apps", "control/dev", "control/held"]:
        folder = ROOT / "build" / study
        rows = json.loads((folder / "states.json").read_text())
        for line, row in zip(
            (folder / "cases.jsonl").read_text().splitlines(), rows, strict=True
        ):
            obj = json.loads(line)
            name = obj["name"]
            assert name == row["name"]
            d = folder / name
            data = subprocess.check_output(["qemu-riscv32", d / "rv32imc"], timeout=15)
            assert hashlib.sha256(data).hexdigest() == row["state_sha256"]
            assert data == subprocess.check_output(
                ["qemu-riscv32", d / "rv32im"], timeout=15
            )
            frames = list(struct.iter_unpack("<128I", data))
            if "expected" in obj:
                for s, x in zip(frames, obj.pop("expected"), strict=True):
                    assert list(s) == (x if isinstance(x, list) else [x] + [0] * 127)
            segments = []
            prev = (0,) * 128
            for op, a, b, r in obj["trace"]:
                if op == 0:
                    post = frames[len(segments)]
                    segments.append(dict(pre=prev, post=post, code=a, arg=b, calls=[]))
                    prev = post
                else:
                    segments[-1]["calls"].append([op, a, b, r])
            assert len(segments) == len(frames)
            obj["trace"] = []
            unique = list({json.dumps(x): x for x in segments}.values())
            target = base / (name + ".bank.json")
            target.write_text(
                json.dumps(dict(scenario=obj, segments=unique), separators=(",", ":"))
            )
            terms.append(f'(include_str "{target.name}")')
            stats[name] = dict(
                study=study,
                transitions=len(unique),
                states=len({s["pre"] for s in unique}),
                sha256=hashlib.sha256(target.read_bytes()).hexdigest(),
            )
    if len(stats) != 210:
        raise ValueError("suite")
    code = (
        "import Segments\nopen Embedded\nset_option maxRecDepth 8192\ndef inputs : List String := [\n"
        + ",\n".join(terms)
        + "]\n"
    )
    code += """
theorem checked : inputs.all certifyBank = true := by native_decide
theorem suite : ∀ s ∈ inputs, ∃ b, readBank s = .ok b ∧ Composes b := by
  intro s hs
  exact bankSound s (List.all_eq_true.mp checked s hs)
#print axioms suite
"""
    p = base / "Paths.lean"
    p.write_text(code)
    subprocess.run(["lean", "-s", "524288", p], cwd=base, env=env, check=True)
    (base / "segments.json").write_text(json.dumps(stats, indent=2) + "\n")


if __name__ == "__main__":
    main()
