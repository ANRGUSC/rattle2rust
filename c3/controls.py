"""Run unmodified upstream .ino controls with the same SDK and QEMU clock."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path
from bench import emulate
from build import ROOT, TARGET


def control(sdk, name):
    rows = json.loads((ROOT / "espbench/programs.json").read_text())["programs"]
    row = next(r for r in rows if r["path"].endswith("/" + name + ".ino"))
    data = (sdk / row["path"]).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != row["blob"]:
        raise ValueError("wrong upstream sketch")
    out = ROOT / "build/c3/controls" / name
    folder = out / name
    folder.mkdir(exist_ok=True, parents=True)
    (folder / (name + ".ino")).write_bytes(data)
    subprocess.run(
        [
            "arduino-cli",
            "compile",
            "--jobs",
            "2",
            "-b",
            TARGET,
            "--output-dir",
            out / "images",
            folder,
        ],
        check=True,
    )
    merged = out / "images" / (name + ".ino.merged.bin")
    flash = merged.read_bytes()
    (out / "images/firmware.ino.merged.bin").write_bytes(flash)
    (out / "image.json").write_text(
        json.dumps(
            {"flash_sha256": hashlib.sha256(flash).hexdigest(), "original": row["blob"]}
        )
    )
    log, _ = emulate(out, 5)
    (out / "serial.log").write_text(log)
    print(name, out / "serial.log", flush=True)


if __name__ == "__main__":
    for name in ("AnalogRead", "LEDCFade", "ledcFrequency"):
        control(Path(sys.argv[1]), name)
