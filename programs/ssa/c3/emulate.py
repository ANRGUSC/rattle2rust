"""Exercise RAM download over a Linux pseudo-terminal using the emulated C3 ROM."""

from pathlib import Path
import argparse
import concurrent.futures as cf
import json
import os
import subprocess
import tty

from esptool.util import FatalError
from trial import data, trial, upload

COMMAND = [
    "qemu-system-riscv32",
    "-M",
    "esp32c3",
    "-icount",
    "shift=1,align=off,sleep=off",
    "-display",
    "none",
    "-nic",
    "none",
    "-monitor",
    "none",
    "-serial",
    "stdio",
    "-global",
    "driver=esp32c3.gpio,property=strap_mode,value=4",
]


def boot(port, parts, pc, path):
    # No board port is used. The PTY is private to this QEMU process.
    master, slave = os.openpty()
    try:
        tty.setraw(slave)
        with subprocess.Popen(
            COMMAND, stdin=master, stdout=master, stderr=subprocess.PIPE
        ) as p:
            try:
                return upload(os.ttyname(slave), parts, pc, path, emulator=True)
            finally:
                p.terminate()
                p.wait(timeout=3)
    finally:
        os.close(slave)
        os.close(master)


def send(port, parts, pc, path):
    failures = []
    for _ in range(12):
        try:
            return boot(port, parts, pc, path)
        except FatalError as e:
            # Only startup failures before the first memory transfer are retryable.
            if "Failed to connect to ESP32-C3" not in str(e):
                raise
            failures.append(str(e).splitlines()[0])
        finally:
            path.with_suffix(".sync").write_text(json.dumps(failures))
    raise RuntimeError("ROM connection retries exhausted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kit", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--profile", type=int, choices=range(4), default=0)
    parser.add_argument("--cases", type=int, nargs="+", default=list(range(1, 101)))
    args = parser.parse_args()
    rows = data(args.kit)
    if not set(args.cases) <= set(range(1, 101)) or len(set(args.cases)) != len(
        args.cases
    ):
        parser.error("specify each index once in 1..100")

    def run(i):
        try:
            row = rows[i - 1]
            trial(args.kit, row, row["results"][args.profile], args.out, None, send)
        except Exception as exc:
            print(i, "FAILED", repr(exc)[:270], flush=True)
            return False
        return True

    with cf.ThreadPoolExecutor(args.jobs) as pool:
        result = list(pool.map(run, args.cases))
    if not all(result):
        raise SystemExit(1)
    retries = sum(
        len(json.loads(f.read_bytes()))
        for i in args.cases
        for f in (args.out / f"{i:03}-{args.profile}").glob("*.sync")
    )
    print(
        f"{len(result)} matched pairs using emulated UART. {retries} startup retries."
    )


if __name__ == "__main__":
    main()
