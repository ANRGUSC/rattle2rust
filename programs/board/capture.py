"""Check a single ESP32-C3 UART capture or recheck all 111 local emulator logs."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

P = Path(__file__).resolve().parents[1]
BUILD = P.parent / "build"
QUEUE = runpy.run_path(str(P / "rtos/check.py"))["verify"]
TAGS = ("APP ", "OBS ", "FILE ", "STORAGE ", "QUEUE ", "RUN ", "MSG ")


def read(name):
    return json.loads((P / (name + ".json")).read_bytes())


def cases():
    for row in read("aot/dev-c3") + read("aot/held-c3"):
        yield "aot", row, BUILD / "aot" / f'{row["index"]:03}' / "uart.log"
    for row in read("storage/c3/flash"):
        yield "storage", row, BUILD / "storage" / row["name"] / "c3/uart.log"
    yield "queue", dict(index=23, **read("rtos/results")), BUILD / "rtos/uart.log"


def digest(rows):
    return hashlib.sha256(("\n".join(rows) + "\n").encode()).hexdigest()


def verify(kind, expected, data):
    log = data.decode(errors="replace")
    if (
        log.count("ESP-ROM:") != 1
        or "ESP-ROM:esp32c3" not in log
        or any(
            x in log
            for x in (
                "FAIL ",
                "panic",
                "abort()",
                "Guru Meditation",
                "assert failed",
                "ERROR",
            )
        )
    ):
        raise ValueError("missing C3 boot, restart or reported error")
    rows = [s for s in log.splitlines() if s.startswith(TAGS)]
    if not rows or not log.rstrip().endswith(rows[-1]) or not data.endswith(b"\n"):
        raise ValueError("missing complete final line")
    ident = expected["build_id"]
    if kind == "aot":
        if (
            rows[0] != "APP build " + ident
            or not re.fullmatch(r"APP done [0-9]+", rows[-1])
            or digest(rows) != expected["uart_sha256"]
            or sum(s.startswith("APP call ") for s in rows)
            != expected["imports_called"]
        ):
            raise ValueError("application trace mismatch")
    elif kind == "storage":
        n = expected["operations"]
        obs = rows[1 : 1 + n]
        if (
            rows[0] != "STORAGE " + ident
            or len(obs) != n
            or digest(obs) != expected["trace_sha256"]
            or sorted(rows[1 + n : -1]) != expected["after_remount"]
            or rows[-1]
            != f'APP done {expected["bulk_written"]} {expected["bulk_read"]}'
        ):
            raise ValueError("storage trace, transfer or remount mismatch")
    elif kind == "queue":
        if any(not s.startswith(("QUEUE ", "RUN ", "MSG ", "APP done ")) for s in rows):
            raise ValueError("unexpected queue record")
        try:
            checked = QUEUE(log, ident)
        except StopIteration as exc:
            raise ValueError("missing queue data") from exc
        if dict(index=23, **checked) != expected:
            raise ValueError("queue result mismatch")
    else:
        raise ValueError(kind)
    return dict(
        kind=kind,
        index=expected["index"],
        build_id=ident,
        raw_sha256=hashlib.sha256(data).hexdigest(),
        origin="unverified",
    )


def replay():
    count = rejected = 0
    for kind, row, path in cases():
        data = path.read_bytes()
        verify(kind, row, data)
        count += 1
        tag = {"aot": b"APP word ", "storage": b"OBS ", "queue": b"MSG "}[kind]
        for changed in (
            data[: data.index(b"APP done ")],
            data + data,
            data.replace(row["build_id"].encode(), b"unknown", 1),
            data.replace(tag, tag + b"9", 1),
        ):
            try:
                verify(kind, row, changed)
            except ValueError:
                rejected += 1
            else:
                raise ValueError(("mutation accepted", kind, row["index"]))
    if (count, rejected) != (111, 444):
        raise ValueError((count, rejected))
    print(count, "emulator logs matched,", rejected, "corrupted logs rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["replay", "aot", "storage", "queue"])
    parser.add_argument("index", nargs="?", type=int)
    parser.add_argument("capture", nargs="?", help="raw file or - for stdin")
    args = parser.parse_args()
    if args.mode == "replay":
        if args.index is not None or args.capture:
            parser.error("replay takes no further arguments")
        replay()
    else:
        match = [
            r for k, r, _ in cases() if k == args.mode and r["index"] == args.index
        ]
        if len(match) != 1 or not args.capture:
            parser.error("expected a valid frozen index and capture")
        data = (
            sys.stdin.buffer.read()
            if args.capture == "-"
            else Path(args.capture).read_bytes()
        )
        print(json.dumps(verify(args.mode, match[0], data), indent=2))
