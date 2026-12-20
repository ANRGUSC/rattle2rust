"""Offline verification and volatile ESP32-C3 UART trials for the paired image kit."""

from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import re
import struct
import time

HERE = Path(__file__).resolve().parent
DRAM, IRAM = 0x3FC90000, 0x40380000
END = b"R2R end 00000000\n"
SOURCE = "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def require(value, reason):
    if not value:
        raise ValueError(reason)


def read_image(raw, row, result, side):
    label = {"c": "reference", "p": "translated"}[side]
    require(sha(raw) == result[label] and len(raw) == result["bytes"], "image identity")
    require(
        raw[:2] == b"\xe9\x02" and raw[12:14] == b"\x05\x00" and raw[23] == 1,
        "C3 header",
    )
    require(sha(raw[:-32]) == raw[-32:].hex(), "image checksum")
    pc = struct.unpack_from("<I", raw, 4)[0]
    cursor = 24
    parts = []
    for base in (DRAM, IRAM):
        a, n = struct.unpack_from("<II", raw, cursor)
        cursor += 8
        require(
            a == base and 0 < n <= 65536 and n % 4 == 0 and cursor + n <= len(raw) - 33,
            "SRAM layout",
        )
        parts.append((a, raw[cursor : cursor + n]))
        cursor += n
    mode = f"{side}{result['profile']}\0".encode()
    require(
        parts[0][1][:3] == mode and row["source"].encode() in parts[0][1], "selector"
    )
    require(IRAM < pc < IRAM + len(parts[1][1]), "entry point")
    if side == "p":
        require(not any(parts[1][1][: pc - IRAM]), "unexpected C++ text")
    return pc, parts


def decode(raw, row, result, side):
    start = f"R2R begin {row['index']:03} {row['source']} {side}{result['profile']}\n".encode()
    cleaned = raw.replace(b"\r\n", b"\n").lstrip(b"\n")
    require(
        cleaned.startswith(start) and cleaned.endswith(END),
        "missing or wrong trial identity or end",
    )
    payload = cleaned[len(start) : -len(END)]
    require(
        re.fullmatch(rb"(?:[0-9a-f]{128}\n)*(?:[0-9a-f]{8}){1,16}\n", payload),
        "malformed frame",
    )
    trace = b"".join(
        struct.pack("<I", v)
        for v, in struct.iter_unpack(">I", bytes.fromhex(payload.decode()))
    )
    require(sha(trace) == result["trace"], "unexpected observation")
    return trace


def upload(port, parts, pc, dest, *, emulator=False):
    """Use the ESP32-C3 ROM RAM loader. Resetting interrupts any running application."""
    import esptool
    from esptool.targets.esp32c3 import ESP32C3ROM
    import serial

    require(esptool.__version__ == "4.9.0", "install esptool==4.9.0")

    # Stop the SLIP decoder reading ahead into the first console line.
    class Stream(serial.Serial):
        launching = False

        @property
        def in_waiting(self):
            return 0 if self.launching else super().in_waiting

    with Stream(port, 115200, timeout=1) as wire:
        chip = ESP32C3ROM(wire, 115200, trace_enabled=False)
        if emulator:
            wire.read_until(b"waiting for download\r\n")
        chip.connect(
            mode="no_reset" if emulator else "default_reset",
            attempts=1 if emulator else 3,
            warnings=False,
        )
        require(not chip.secure_download_mode, "secure download mode")
        model = chip.get_chip_description()
        require(model.startswith("ESP32-C3"), "expected an ESP32-C3")
        for base, data in parts:
            block = chip.ESP_RAM_BLOCK
            chip.mem_begin(len(data), (len(data) + block - 1) // block, block, base)
            for offset in range(0, len(data), block):
                chip.mem_block(data[offset : offset + block], offset // block)
        wire.launching = True
        chip.mem_finish(pc)
        wire.launching = False
        wire.timeout = 0.4
        raw = bytearray()
        limit = time.monotonic() + 45
        while time.monotonic() < limit and len(raw) < 2000000:
            raw.extend(wire.read(max(1, wire.in_waiting)))
            if b"R2R end " in raw[-32:] and raw.endswith(b"\n"):
                break
        dest.write_bytes(raw)
        return model, bytes(raw)


def data(root):
    info = json.loads((root / "manifest.json").read_bytes())
    require(info["frozen"] == SOURCE, "unexpected benchmark")
    rows = info["sketches"]
    require([x["index"] for x in rows] == list(range(1, 101)), "index coverage")
    for row in rows:
        require(
            sha((root / "ports" / f"{row['index']:03}.rt").read_bytes())
            == row["source"],
            "translation changed",
        )
        require(
            [r["profile"] for r in row["results"]] == list(range(4)), "profile coverage"
        )
    return rows


def pair(root, row, r):
    res = []
    for side in "cp":
        path = root / "images" / f"{row['index']:03}" / f"{side}{r['profile']}.bin"
        pc, parts = read_image(path.read_bytes(), row, r, side)
        res.append((pc, parts))
    (pc, c), (entry, p) = res
    require(
        entry == pc
        and c[0][1][1:] == p[0][1][1:]
        and c[1][1][pc - IRAM :] == p[1][1][pc - IRAM :]
        and any(c[1][1][: pc - IRAM]),
        "unpaired images",
    )
    return res


def trial(root, row, result, out, port, device=upload):
    images = pair(root, row, result)
    dest = out / f"{row['index']:03}-{result['profile']}"
    dest.mkdir(parents=True, exist_ok=False)
    summary = dict(
        index=row["index"],
        name=row["name"],
        profile=result["profile"],
        started=datetime.now(timezone.utc).isoformat(),
        baud=115200,
        origin="serial, unverified" if device is upload else "emulated serial",
        expected=result,
        observations=[],
    )
    captures = []
    for side, (pc, parts) in zip("cp", images, strict=True):
        model, raw = device(port, parts, pc, dest / (side + ".uart"))
        captures.append(decode(raw, row, result, side))
        summary["observations"].append(dict(side=side, model=model, capture=sha(raw)))
    require(captures[0] == captures[1], "inconsistent observations")
    (dest / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(
        f"{row['index']:03} {row['name']} matched {result['calls']} calls ({result['terminal']})",
        flush=True,
    )


def replay(rows, directory):
    """Check saved transcripts again without communicating with any device."""
    reports = sorted(directory.glob("*/result.json"))
    require(reports, "no saved pairs")
    seen = set()
    for path in reports:
        record = json.loads(path.read_bytes())
        index, profile = record["index"], record["profile"]
        require(
            1 <= index <= 100 and 0 <= profile <= 3 and (index, profile) not in seen,
            "bad index or duplicate trial",
        )
        seen.add((index, profile))
        row = rows[index - 1]
        result = row["results"][profile]
        require(
            result == record["expected"] and record["name"] == row["name"],
            "metadata drift",
        )
        packets = []
        for side, meta in zip("cp", record["observations"], strict=True):
            raw = (path.parent / (side + ".uart")).read_bytes()
            require(
                meta["side"] == side and meta["capture"] == sha(raw), "capture changed"
            )
            packets.append(decode(raw, row, result, side))
        require(packets[0] == packets[1], "observation mismatch")
    folders = {p.parent for p in directory.glob("*/*.uart")}
    require(
        folders == {p.parent for p in reports}, "incomplete pair in capture directory"
    )
    print(
        f"Checked {len(seen)} saved pairs. Capture origin requires independent evidence."
    )
    return seen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    sub.add_parser("verify", help="inspect all 800 images without a device")
    replay_cmd = sub.add_parser("replay", help="check saved serial records offline")
    replay_cmd.add_argument("directory", type=Path)
    action = sub.add_parser(
        "ram", help="reset a dedicated board and run a C++/Rattle pair in SRAM"
    )
    action.add_argument("--port", required=True)
    group = action.add_mutually_exclusive_group(required=True)
    group.add_argument("--case", type=int, choices=range(1, 101), metavar="1..100")
    group.add_argument("--all", action="store_true")
    action.add_argument("--profile", type=int, choices=range(4), default=0)
    action.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    rows = data(HERE)
    if args.mode == "replay":
        replay(rows, args.directory)
        return
    if args.mode == "verify":
        for row in rows:
            for result in row["results"]:
                pair(HERE, row, result)
        print(
            "Verified 100 translations and 800 images in 400 pairs. No device connected by this command."
        )
        return
    for row in rows if args.all else [rows[args.case - 1]]:
        trial(HERE, row, row["results"][args.profile], args.out, args.port)


if __name__ == "__main__":
    main()
