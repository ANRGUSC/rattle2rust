"""Read-only serial check, or run a disposable copy of the merged flash in QEMU."""

import argparse, hashlib, json, subprocess, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = [
    "R2R button 0 3",
    "R2R button 1 2",
    "R2R sample 1 5 0 3 2 0 0",
    "R2R button 0 19",
    "R2R button 1 18",
    "R2R sample 2 37 8 19 18 0 0",
    "R2R sample 3 37 8 19 18 0 0",
]


def validate(text, name, stimulated, physical=False):
    if any(
        x in text
        for x in (
            "assert failed",
            "Guru Meditation",
            "R2R device error",
            "abort()",
            "panic'ed",
        )
    ):
        raise ValueError("firmware exception")
    lines = [s.strip() for s in text.splitlines() if s.startswith("R2R ")]
    boot = "R2R boot " + name
    fixtures = [s for s in lines if s.startswith("R2R fixture")]
    if fixtures != (["R2R fixture GPIO6-4 GPIO7-5"] if physical else []):
        raise ValueError("wrong physical fixture marker")
    if name == "StartCounter":
        # The image reboots inside setup, so it never reaches loop.
        values = []
        for line in lines:
            if len(values) % 3 == 0:
                expected = boot
            elif len(values) % 3 == 1:
                expected = f"R2R value 7 {len(values) // 3 + 1}"
            else:
                expected = "R2R message 9 4"
            if line != expected:
                raise ValueError("unexpected cold-boot counter trace")
            values.append(line)
        if len(values) < 9:
            raise ValueError("need three persisted boot reports")
        return values[-(len(values) % 3 + 2)]
    if (
        not lines
        or lines[0] != boot
        or sum(x.startswith("R2R boot ") for x in lines) != 1
    ):
        raise ValueError("expected a single matching boot")
    live = [line.split() for line in lines if line.startswith("R2R live ")]
    if len(live) < 2:
        raise ValueError("need two heartbeats")
    previous = 0
    for row in live:
        if len(row) != 9 or row[2] != name:
            raise ValueError("heartbeat format")
        polls, delivered, pending, lost, a, b = map(int, row[3:])
        if (
            polls <= previous
            or pending > 32
            or any(
                v < 0 or v > 0xFFFFFFFF for v in (polls, delivered, pending, lost, a, b)
            )
        ):
            raise ValueError("stalled consumer")
        if stimulated and (delivered, pending, lost, a, b) != (37, 0, 8, 19, 18):
            raise ValueError("wrong final counters")
        if not stimulated and lost:
            raise ValueError("unexpected overflow")
        if name in ("LEDCSoftwareFade", "LEDCSingleChannel"):
            phase = polls % 102
            if a != 5 * min(phase, 102 - phase) or b != int(phase >= 51):
                raise ValueError("fade phase mismatch")
        if name == "SigmaDelta" and a != polls % 256:
            raise ValueError("duty mismatch")
        previous = polls
    if (
        stimulated
        and [s for s in lines if s.startswith(("R2R button", "R2R sample"))] != EXPECTED
    ):
        raise ValueError("wrong event reports")
    return live[-1]


def emulate(folder, seconds):
    raw = (folder / "images/firmware.ino.merged.bin").read_bytes()
    manifest = json.loads((folder / "image.json").read_text())
    if hashlib.sha256(raw).hexdigest() != manifest["flash_sha256"]:
        raise ValueError("merged image mismatch")
    with tempfile.TemporaryDirectory() as tmp:
        flash = Path(tmp) / "flash.bin"
        flash.write_bytes(raw)
        cmd = [
            "qemu-system-riscv32",
            "-M",
            "esp32c3",
            "-nographic",
            "-icount",
            "shift=3,align=off,sleep=off",
            "-nic",
            "none",
            "-drive",
            f"file={flash},if=mtd,format=raw",
        ]
        with subprocess.Popen(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        ) as child:
            try:
                data, _ = child.communicate(timeout=seconds)
                raise RuntimeError(
                    "unexpected exit: " + data.decode(errors="replace")[-500:]
                )
            except subprocess.TimeoutExpired:
                child.terminate()
                data, _ = child.communicate(timeout=5)
    return data.decode(errors="replace"), manifest


def monitor(device, seconds):
    import serial

    with serial.Serial(device, 115200, timeout=0.2) as uart:
        print("Reset the C3 now.", flush=True)
        start = time.monotonic()
        data = bytearray()
        while time.monotonic() - start < seconds:
            data.extend(uart.read(1024))
    return data.decode(errors="replace")


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    group = arg.add_mutually_exclusive_group(required=True)
    group.add_argument("--qemu", metavar="BUILD")
    group.add_argument("--serial", metavar="PORT")
    arg.add_argument("--seconds", type=int)
    args = arg.parse_args()
    if args.serial:
        data = monitor(args.serial, args.seconds or 25)
        name = "FunctionalInterruptStruct"
        test = True
    else:
        if args.qemu == "loopback":
            arg.error("loopback requires a physical board")
        data, m = emulate(
            ROOT / "build/c3" / args.qemu,
            args.seconds
            or {
                "StartCounter": 26,
                "WireScan": 16,
                "ledcWrite_RGB": 70,
                "LEDCFade": 12,
            }.get(args.qemu, 8),
        )
        name = m["program"]
        test = m["timer"]
    print(data, flush=True)
    print("PASS", validate(data, name, test, physical=bool(args.serial)))
