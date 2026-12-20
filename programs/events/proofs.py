"""Pair the unmodified C++ and translated Rattle at the synchronous ABI."""

from pathlib import Path
import sys, json, hashlib, subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "build/events"
sys.path.insert(0, str(HERE.parent / "io"))
from produce import verify, read_image, FLAGS, IRQ


def run():
    FLAGS["LEDCGammaFade"] = ["fade_ended", "fade_in"]
    IRQ["LEDCGammaFade"] = ["_Z12LED_FADE_ISRv"]
    IRQ["Basic"] = ["cb" + str(i) for i in range(42)]
    results = []
    rows = json.loads((OUT / "states.json").read_bytes())
    for i, r in zip([9, 16, 18, 28], rows, strict=True):
        name = r["name"]
        d = OUT / name
        subprocess.run(
            [
                "bash",
                HERE.parent / "finite/build.sh",
                d,
                "0",
                "../events/device.cpp",
                "-Wl,-u,operation",
                *["-Wl,-u," + sym for sym in IRQ.get(name, [])],
            ],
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
