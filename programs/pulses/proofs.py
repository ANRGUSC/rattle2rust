"""Pair the unmodified C++ and translated Rattle at the synchronous ABI."""

from pathlib import Path
import sys, json, hashlib, subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "build/pulses"
sys.path.insert(0, str(HERE.parent / "io"))
from produce import verify, read_image, FLAGS


def run():
    FLAGS["RMT_CPUFreq_Test"] = ["_ZZ4loopvE1i"]
    results = []
    rows = json.loads((OUT / "states.json").read_bytes())
    for i, r in zip([3, 32, 79], rows, strict=True):
        name = r["name"]
        d = OUT / name
        subprocess.run(
            ["bash", HERE.parent / "finite/build.sh", d, "0", "../pulses/device.cpp"],
            check=True,
        )
        image = read_image(d / "pair.elf")[-1]
        info = verify(dict(name=name, image=image), OUT, OUT)
        src = (d / "program.rt").read_bytes()
        results.append(
            dict(
                index=i,
                **r,
                port=hashlib.sha256(src).hexdigest(),
                **{k: v for k, v in info.items() if k != "name"}
            )
        )
    (OUT / "results.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    run()
