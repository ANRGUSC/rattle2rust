"""Regenerate the actual Bluetooth pair without rebuilding the other 99 sketches."""
import json
import sys
from frontend import HERE, OUT, compile_ir
# frontend prepends programs/image, which has its own translate.py.
sys.path.insert(0, str(HERE))
from translate import translate
from compile import syntax
from run import run

def record(name):
    rows = json.loads((HERE / ("dev-" + name + ".json")).read_bytes())
    row, = (r for r in rows if r["index"] == 73)
    return row


if __name__ == "__main__":
    row = compile_ir(73)
    if row != record("ir"):
        raise ValueError(f"Bluetooth compiler input drift: {row} vs {record('ir')}")
    translate(73)
    syntax(73)
    pair = run(73, ("rv32im", "rv32imc"), (0, 1, 2, 3))
    (OUT / "073/paired.json").write_text(json.dumps(pair, indent=2) + "\n")
    ref = record("results")
    if pair != ref:
        delta = sorted(k for k in set(pair) | set(ref) if pair.get(k) != ref.get(k))
        raise ValueError(f"Bluetooth reference mismatch in {delta}")
    print("Bluetooth pair, code, all recorded profiles and controls reproduced.")
