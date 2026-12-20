"""Build one independently bootable C3 application per ready-profile sketch.
Compare UART to the C++ oracle only after the application has run.
"""

from pack import OUT, HERE
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import json
import os
import selectors
import struct
import subprocess
import tempfile
import time

ROOT = OUT.parent / "standalone"
READY = json.loads((HERE.parent / "ready.json").read_bytes())
OPEN = json.loads((HERE.parent / "open.json").read_bytes())


def sha(b):
    return hashlib.sha256(b).hexdigest()


def build(d, i):
    p = OUT / f"{i:03}"
    raw = (p / "app.json").read_bytes()
    if sha(raw) != OPEN[i - 1]["sha256"]:
        raise ValueError("open image drift")
    app = json.loads(raw)
    data = (p / "ref2.bin").read_bytes()
    n = struct.unpack_from("<I", data)[0]
    acts = data[8 : 8 + 8 * n]
    memory = data[8 + 8 * n + 132 :]
    if (
        len(memory) != 524288
        or n != len(app["code"])
        or sha(acts) != READY[i - 1]["translation_sha256"]
    ):
        raise ValueError("bad program")
    if sha(memory[65536 : 65536 + 4 * n]) != READY[i - 1]["code_sha256"]:
        raise ValueError("bad text")
    calls = {r["pc"] for r in app["imports"]}
    initial = [(k, v) for k, (v,) in enumerate(struct.iter_unpack("<I", memory)) if v]
    header = struct.pack(f"<{2+len(calls)}I", n, len(calls), *sorted(calls))
    body = struct.pack("<I", len(initial)) + b"".join(
        struct.pack("<II", k, v) for k, v in initial
    )
    (d / "bank.bin").write_bytes(header + acts + body)
    step = (HERE.parent / "Step.rt").read_text()
    if step not in (OUT / "program.rs").read_text():
        raise ValueError("parser input drift")
    common = (HERE / "driver.rs").read_text().split("#[no_mangle]", 1)[0]
    (d / "bank.rs").write_text(
        common
        + (HERE / "live.rs").read_text()
        + step.replace("s: &mut [u32]", "s: &mut Memory")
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
        ["bash", HERE / "link.sh", "live"],
        ["bash", HERE / "flash.sh"],
    ):
        proc = subprocess.run(cmd, cwd=d, capture_output=True)
        if proc.returncode:
            raise ValueError((i, proc.stderr[-1300:]))
    return calls


def boot(d, *, marker=b"APP done ", timeout=25):
    # QEMU writes only to a disposable copy of the locally generated flash.
    (d / "emulation.bin").write_bytes((d / "flash.bin").read_bytes())
    cmd = [
        "qemu-system-riscv32",
        "-M",
        "esp32c3",
        "-nographic",
        "-nic",
        "none",
        "-icount",
        "shift=1,align=off,sleep=off",
        "-drive",
        "file=emulation.bin,if=mtd,format=raw",
    ]
    log = bytearray()
    with subprocess.Popen(
        cmd, cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    ) as child:
        try:
            with selectors.DefaultSelector() as sel:
                sel.register(child.stdout, selectors.EVENT_READ)
                matched = False
                until = time.monotonic() + timeout
                while time.monotonic() < until and len(log) < 4_000_000:
                    if not sel.select(timeout=1):
                        continue
                    block = os.read(child.stdout.fileno(), 65536)
                    if not block:
                        break
                    start = max(0, len(log) - len(marker) + 1)
                    log.extend(block)
                    matched = matched or log.find(marker, start) >= 0
                    if matched and log.endswith(b"\n"):
                        break
        finally:
            child.terminate()
            child.wait(timeout=5)
    return log.decode(errors="replace")


def check(log, identity, i, calls):
    path = OUT / f"{i:03}" / "ref2.frames"
    raw = path.read_bytes()
    if sha(raw) != READY[i - 1]["trace_sha256"]:
        raise ValueError("oracle drift")
    frames = list(struct.iter_unpack("<33I", raw[:-393216]))
    expected = [f"APP build {identity}"]
    for row in frames:
        if row[32] in calls:
            expected.append(
                "APP call " + " ".join(f"{v:x}" for v in (row[32], *row[10:18]))
            )
    count = len(expected) - 1
    expected.extend(f"APP word {j:x} {x:x}" for j, x in enumerate(frames[-1]))
    expected.extend(
        f"APP word {j+33:x} {x:x}"
        for j, (x,) in enumerate(struct.iter_unpack("<I", raw[-393216:]))
        if x
    )
    expected.append(f"APP done {len(frames)}")
    actual = [s for s in log.splitlines() if "APP " in s]
    if (
        actual != expected
        or log.count("ESP-ROM:") != 1
        or any(
            s in log
            for s in ("panic", "abort()", "Guru Meditation", "ERROR", "assert failed")
        )
    ):
        first = next(((a, b) for a, b in zip(actual, expected) if a != b), None)
        raise ValueError((i, len(actual), len(expected), first, log[-300:]))
    return count, sha(("\n".join(actual) + "\n").encode())


def run(i):
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        d = Path(tmp)
        calls = build(d, i)
        log = boot(d)
        identity = (d / "build.id").read_text().strip()
        count, output = check(log, identity, i, calls)
        if count == 0 and i != 9:
            raise ValueError((i, "no device calls"))
        folder = ROOT / f"{i:03}"
        folder.mkdir(exist_ok=True)
        (folder / "uart.log").write_text(log)
        (d / "flash.bin").replace(folder / "flash.bin")
        row = dict(
            index=i,
            build_id=identity,
            imports_called=count,
            uart_sha256=output,
            application_bytes=(d / "app.bin").stat().st_size,
        )
        print(i, count, flush=True)
        return row


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices", type=int, nargs="*")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    ROOT.mkdir(exist_ok=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(run, args.indices or range(1, 101)))
    if not args.indices:
        (ROOT / "results.json").write_text(json.dumps(rows, indent=2) + "\n")
