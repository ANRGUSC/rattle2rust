"""Verify a pinned integrator ELF and replay a captured, debugger-paced trace.

Only the separate capture command can touch a serial port or debugger.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime
import hashlib
import json
from pathlib import Path
import re
import struct
import sys

EXAMPLE = Path(__file__).resolve().parents[1] / "antt-c3-example"
sys.path.insert(0, str(EXAMPLE))
import step_trace as rv  # noqa: E402

ELF = "19b6bf04076e476fa3c29f10849e5740ec0bd8f556fb9c1bdc024f1335e80757"
KERNEL = "734669e8da9dffc1d541cdaccf17b19bfbe77a7717ce01195d905114f406c9a5"
BASE = 0x40380000
STOP = 0x40380172
STACK = 0x3FCBFFD0
STEPS = 815
FORMAT = "integrator-jtag-v1"
TARGET = "esp32c3"
FIELDS = set("""
    format source board serial started baud debugger target rom_pc mstatus
    identities before after stack uart states
""".split())
MASK = (1 << 32) - 1


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def decode_json(data):
    def unique(pairs):
        result = dict(pairs)
        check(len(result) == len(pairs), "duplicate JSON key")
        return result

    return json.loads(data, object_pairs_hook=unique)


def load_segment(elf):
    check(digest(elf) == ELF, "unexpected ELF digest")
    entry, phoff = struct.unpack_from("<II", elf, 24)
    size, count = struct.unpack_from("<HH", elf, 42)
    check(entry == BASE and size == 32, "unexpected entry or program headers")
    segments = [struct.unpack_from("<8I", elf, phoff + i * size) for i in range(count)]
    segment, = [p for p in segments if p[0] == 1]
    _, offset, va, pa, length, mem_size, flags, _ = segment
    check(va == pa == BASE and flags == 5 and length == mem_size == 532,
          "unexpected segment mapping")
    return elf[offset:offset + length]


def oracle(segment):
    total = 0xFFFFFFFA
    rows = []
    for left, right, ticks in struct.iter_unpack("<III", segment[0x184:]):
        total = (total + left * ticks + right * ticks) & MASK
        rows.append(total)
    check(len(rows) == 12 and total == 6141934, "unexpected linked input")
    return rows, ("".join(f"SUM {n:08x}\n" for n in rows) + "END\n").encode("ascii")


def stack_image(regs):
    # In increasing RAM address order, from sp through sp + 44.
    return struct.pack("<12I", *reversed([BASE + 12, regs[8], regs[9], *regs[18:27]]))


@dataclass(frozen=True)
class Baseline:
    segment: bytes
    expected: bytes
    identities: dict


def baseline(root):
    """Recheck the QEMU run, then bind the exact artifacts used by capture."""
    segment = load_segment((root / "firmware.elf").read_bytes())
    rows, output = oracle(segment)
    report = (root / "report.json").read_bytes()
    loop = (root / "loop.json").read_bytes()
    source = decode_json(report)
    linked = decode_json(loop)
    fw = source["firmware"]
    check(source["both"] is True and source["reprove"] is False, "source replay settings")
    check(source["antt_revision"] == "3237c1496bb7566637d2bacf51c67d8c984d4e56",
          "unexpected source revision")
    check(fw["source_sha256"] == digest((EXAMPLE / "kernel.rt").read_bytes()) == KERNEL,
          "source digest mismatch")
    check(fw["elf_sha256"] == linked["elf_sha256"] == ELF, "reports identify different ELF")
    if any(key in meta for meta in (fw, linked) for key in ("layout", "image_sha256")):
        primary = {"entry": hex(BASE), "main": hex(BASE + 0x12),
                   "weight": hex(BASE + 0x17c), "advance": hex(BASE + 0x178),
                   "samples": hex(BASE + 0x184)}
        check(all(meta.get("layout") == primary and meta.get("image_sha256") == digest(segment)
                  for meta in (fw, linked)), "inconsistent primary layout or segment")
    check(fw["observations"] == rows and linked["final_total"] == rows[-1]
          and linked["wfi_pc"] == hex(STOP) and linked["readings"] == 12
          and linked["stack_stores"] == 12 and linked["uart_stores"] == len(output),
          "inconsistent observations")
    for meta, goal in [(source, "Weighted.all_streams"), (linked, "Weighted.Loop.boot_execution")]:
        deps = meta["audits"][goal]
        check(isinstance(deps, list) and set(deps) <= {"propext", "Classical.choice", "Quot.sound"},
              f"unexpected audit for {goal}")
    uart = (root / "firmware.uart").read_bytes()
    check(uart.removeprefix(b"Not initializing SPI Flash\n") == output, "unexpected QEMU UART")
    trace = (root / "firmware.trace").read_bytes()
    observed = rv.validate(rv.frames(trace.decode()), segment, output)
    check(observed["transitions"] == STEPS and all(fw["steps"][key] == value
                                                   for key, value in observed.items()),
          "QEMU evidence mismatch")
    checker = Path(rv.__file__)
    layouts = checker.with_name("image_layout.py")
    return Baseline(segment, output, {
        "elf": ELF, "segment": digest(segment), "source": KERNEL,
        "report": digest(report), "loop": digest(loop), "qemu_trace": digest(trace),
        "qemu_uart": digest(uart), "checker": digest(checker.read_bytes()),
        "layouts": digest(layouts.read_bytes()) if layouts.exists() else None,
        "verifier": digest(Path(__file__).read_bytes()),
        "capture": digest(Path(__file__).with_name("capture.py").read_bytes())
    })


def label_ok(name):
    return isinstance(name, str) and bool(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,63}", name))


def ready_in_rom(pc, mstatus):
    return (type(pc) is int and 0x40000000 <= pc < 0x40060000 and pc % 2 == 0
            and type(mstatus) is int and 0 <= mstatus <= MASK and not mstatus & 8)


def verify_capture(ref, record):
    check(isinstance(record, dict) and set(record) == FIELDS, "capture fields")
    check(all(isinstance(record[key], str) for key in
              ["started", "debugger", "serial"]), "capture metadata")
    check(record["format"] == FORMAT and record["target"] == TARGET,
          "wrong capture format or target")
    check(record["source"] == "openocd-single-step+uart0" and label_ok(record["board"])
          and record["debugger"].startswith("Open On-Chip Debugger")
          and ready_in_rom(record["rom_pc"], record["mstatus"])
          and record["serial"].startswith("/dev/") and record["baud"] == 115200
          and datetime.fromisoformat(record["started"]).tzinfo is not None, "capture provenance")
    check(record["identities"] == ref.identities, "baseline changed")
    check(record["before"] == record["after"] == ref.segment.hex(), "RAM readback mismatch")
    check(record["uart"] == ref.expected.hex(), "UART byte mismatch")
    snapshots = record["states"]
    check(isinstance(snapshots, list) and len(snapshots) == STEPS + 1 and all(
        isinstance(row, list) and len(row) == 33
        and all(type(x) is int and 0 <= x <= MASK for x in row) for row in snapshots
    ), "bad state count or RV32 word")
    states = [(row[0], tuple(row[1:])) for row in snapshots]
    check(record["stack"] == stack_image(states[0][1]).hex(), "saved frame mismatch")
    return rv.validate(states, ref.segment, ref.expected)


def replay(ref, path, expected):
    blob = path.read_bytes()
    check(digest(blob) == expected, "capture digest mismatch")
    record = decode_json(blob)
    results = verify_capture(ref, record)
    return {"kind": "offline replay of a submitted capture", "board_label": record["board"],
            "capture_sha256": expected, "hardware_attested": False, **results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="complete weighted-c3 output directory")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--sha256", help="capture receipt kept separately by the operator")
    args = parser.parse_args()
    if bool(args.record) != bool(args.sha256):
        parser.error("--record and --sha256 go together")
    ref = baseline(args.run)
    if args.record:
        result = replay(ref, args.record, args.sha256)
    else:
        result = {"kind": "QEMU only", "hardware_attested": False, "identities": ref.identities}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
