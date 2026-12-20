"""Build independent ESP32-C3 IDF applications and check serial output in Espressif QEMU."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from run import IMAGE, INPUT, OUT, inputs, sha

BOARD = IMAGE / "board"
sys.path.insert(0, str(BOARD))
from standalone import boot, check


def live():
    text = (BOARD / "live.rs").read_text()
    # Retain the sparse arena and reporting ABI, omit the interpreter's text table.
    for old, new in [
        (
            "// Linked to the same sparse arena and Step.rt as the banked self-tests.\n",
            "",
        ),
        ("let mut cursor = code + 2 * words;", "let mut cursor = code;"),
        ("        let j = code + (pc - 65536) / 2;\n", ""),
        ("program(s, read(j), read(j + 1), reject);", "program(s, 0, 0, reject);"),
    ]:
        if text.count(old) != 1:
            raise ValueError("live ABI drift")
        text = text.replace(old, new)
    return text


def build(d, record):
    i = record["index"]
    rows, initial, _, _, info = inputs(i)
    app = json.loads((INPUT / f"{i:03}" / "app.json").read_bytes())
    calls = sorted({label["pc"] for label in app["imports"]})
    data = [
        (j, v) for j, (v,) in enumerate(struct.iter_unpack("<I", initial[132:])) if v
    ]
    header = struct.pack(f"<{3+len(calls)}I", len(rows), len(calls), *calls, len(data))
    (d / "bank.bin").write_bytes(
        header + b"".join(struct.pack("<II", j, v) for j, v in data)
    )
    source = (OUT / f"{i:03}" / "Program.rt").read_text()
    if sha(source.encode()) != record["source_sha256"] or info["index"] != i:
        raise ValueError("unverified Rattle source")
    memory = (BOARD / "driver.rs").read_text().split("#[no_mangle]", 1)[0]
    (d / "bank.rs").write_text(
        memory + live() + source.replace("s: &mut [u32]", "s: &mut Memory")
    )
    for cmd in (
        [
            "rustc",
            "+1.90.0",
            "--edition=2021",
            "--target=riscv32imc-unknown-none-elf",
            "--crate-type=staticlib",
            "-Copt-level=2",
            "-Cpanic=abort",
            "-Coverflow-checks=yes",
            "-Clto=fat",
            "bank.rs",
        ],
        ["bash", BOARD / "link.sh", "live"],
        ["bash", BOARD / "flash.sh"],
    ):
        p = subprocess.run(cmd, cwd=d, capture_output=True, timeout=180)
        if p.returncode:
            raise ValueError((i, p.stdout[-450:], p.stderr[-1200:]))
    return set(calls)


def run(record):
    i = record["index"]
    out = OUT / f"{i:03}"
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        d = Path(tmp)
        calls = build(d, record)
        log = boot(d)
        identity = (d / "build.id").read_text().strip()
        count, digest = check(log, identity, i, calls)
        if (count == 0) != (i == 9):
            raise ValueError(("empty", i))
        (out / "uart.log").write_text(log)
        (d / "flash.bin").replace(out / "flash.bin")
        row = dict(
            index=i,
            build_id=identity,
            imports_called=count,
            uart_sha256=digest,
            application_bytes=(d / "app.bin").stat().st_size,
        )
        print(i, count, row["application_bytes"], flush=True)
        return row


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("split", choices=["dev", "held"])
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    records = json.loads((OUT / (args.split + ".json")).read_bytes())
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(run, records))
    (OUT / (args.split + "-c3.json")).write_text(json.dumps(rows, indent=2) + "\n")
