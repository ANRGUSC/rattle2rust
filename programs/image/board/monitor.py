"""Check a captured UART transcript. The bytes cannot attest to a physical board."""

import argparse
import hashlib
import json
from pathlib import Path
import sys


def verify(log, identity, negative=False, n=200):
    if len(identity) != 64 or len(bytes.fromhex(identity)) != 32:
        raise ValueError("invalid build identifier")
    if log.count("ESP-ROM:") > 1 or any(
        x in log
        for x in ("panic", "assert failed", "Guru Meditation", "abort()", "ERROR")
    ):
        raise ValueError("reset or firmware error")
    expected = [f"R2R build {identity}", f"R2R begin {n}"] + (
        ["R2R image 0 3"]
        if negative
        else [f"R2R image {i} 0" for i in range(n)] + [f"R2R pass {n}"]
    )
    rows = [line for line in log.splitlines() if "R2R" in line]
    if rows != expected:
        raise ValueError(f"wrong build or failed sequence ({len(rows)} rows)")
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", help="capture file or - for standard input")
    parser.add_argument("--ready", action="store_true")
    args = parser.parse_args()
    report = Path(__file__).with_name("ready.json" if args.ready else "results.json")
    identity = json.loads(report.read_bytes())[1]["build_id"]
    data = sys.stdin.buffer.read() if args.log == "-" else Path(args.log).read_bytes()
    n = 100 if args.ready else 200
    verify(data.decode(errors="replace"), identity, n=n)
    print(
        json.dumps(
            dict(
                build_id=identity,
                uart_sha256=hashlib.sha256(data).hexdigest(),
                matched=n,
                origin="unverified",
            ),
            indent=2,
        )
    )
