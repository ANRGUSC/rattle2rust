"""Opt-in lab runner for a halted ESP32-C3 in ROM download mode.

The operator supplies a dedicated local OpenOCD session and an independent
RX-only UART0 adapter. The script writes volatile RAM, stages PC and
single-steps to the first WFI. It never resets, flashes or resumes the chip.
"""
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import select
import socket
import struct
import termios
import time
import tty

from evidence import (BASE, FORMAT, STACK, STEPS, STOP, TARGET, baseline, check,
                      digest, label_ok, ready_in_rom, rv, verify_capture)

GPRS = ("zero ra sp gp tp t0 t1 t2 fp s1 a0 a1 a2 a3 a4 a5 a6 a7 "
        "s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6").split()


class OpenOCD:
    """OpenOCD's Tcl RPC. No operator strings are sent to the Tcl interpreter."""

    def __init__(self, sock):
        self.sock = sock

    def cmd(self, expr):
        script = 'set status [catch {' + expr + '} result]; format "%d:%s" $status $result'
        self.sock.sendall(script.encode() + b"\x1a")
        buf = bytearray()
        while b"\x1a" not in buf:
            part = self.sock.recv(4096)
            check(part and len(buf) < 65536, "truncated or oversized OpenOCD reply")
            buf.extend(part)
        check(buf.count(26) == 1 and buf[-1] == 26, "unexpected OpenOCD notification")
        result = buf[:-1].decode()
        check(result.startswith("0:"), f"OpenOCD command failed: {result[:200]}")
        return result[2:].strip()

    def regs(self, names, force=True):
        cmd = "get_reg " + ("-force " if force else "") + "{" + " ".join(names) + "}"
        pairs = self.cmd(cmd).split()
        check(len(pairs) == 2 * len(names) and set(pairs[::2]) == set(names),
              "missing or duplicate registers")
        values = dict(zip(pairs[::2], pairs[1::2]))
        result = tuple(int(values[name], 0) for name in names)
        check(all(0 <= v <= 0xFFFFFFFF for v in result), "invalid RV32 register")
        return result

    def snapshot(self, force=True):
        pc, *r = self.regs(["pc", *GPRS], force)
        check(r[0] == 0, "invalid x0")
        return pc, tuple(r)

    def probe(self):
        version = self.cmd("version")
        check(version.startswith("Open On-Chip Debugger"), "unexpected debugger")
        check(self.cmd("target names") == TARGET and self.cmd("target current") == TARGET,
              "requires exactly one esp32c3 target")
        check(self.cmd("esp32c3 curstate") == "halted", "target must already be halted")
        pc, regs = self.snapshot()
        mstatus, = self.regs(["mstatus"])
        check(ready_in_rom(pc, mstatus), "expected halted ROM with interrupts disabled")
        return version, pc, mstatus, regs

    def read(self, address, size):
        values = self.cmd(f"read_memory {address:#x} 32 {size // 4}").split()
        check(4 * len(values) == size, "incomplete memory read")
        return b"".join(struct.pack("<I", int(x, 0)) for x in values)

    def install(self, segment):
        for offset in range(0, len(segment), 128):
            data = segment[offset:offset+128]
            words = " ".join(hex(n) for (n,) in struct.iter_unpack("<I", data))
            self.cmd(f"write_memory {BASE+offset:#x} 32 {{{words}}}")
        before = self.read(BASE, len(segment))
        check(before == segment, "RAM differs from ELF before stepping")
        self.cmd(f"set_reg {{pc {BASE:#x}}}")
        return before


@contextmanager
def receiver(path):
    """Linux raw 115200 8N1, with no hardware control lines wired."""
    check(path.startswith("/dev/"), "specify a local UART adapter")
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOCTTY)
    try:
        old = termios.tcgetattr(fd)
        try:
            tty.setraw(fd, termios.TCSANOW)
            cfg = termios.tcgetattr(fd)
            cfg[2] &= ~(termios.CSTOPB | termios.CRTSCTS)
            cfg[2] |= termios.CLOCAL | termios.CREAD
            cfg[4] = cfg[5] = termios.B115200
            termios.tcsetattr(fd, termios.TCSANOW, cfg)
            yield fd
        finally:
            termios.tcsetattr(fd, termios.TCSANOW, old)
    finally:
        os.close(fd)


def receive(fd, n):
    data = bytearray()
    deadline = time.monotonic() + 2
    while len(data) < n:
        timeout = deadline - time.monotonic()
        check(timeout > 0 and select.select([fd], [], [], timeout)[0], "UART timeout")
        chunk = os.read(fd, n + 1 - len(data))
        check(chunk, "UART closed")
        data.extend(chunk)
    check(len(data) == n and not select.select([fd], [], [], .25)[0], "extra UART bytes")
    return bytes(data)


def capture(ref, device, fd, board, serial):
    started = datetime.now(timezone.utc).isoformat()
    version, rom_pc, mstatus, regs = device.probe()
    before = device.install(ref.segment)
    # set_reg may be staged in the debugger until the first step.
    initial = device.snapshot(force=False)
    check(initial == (BASE, regs), "entry state mismatch")
    states = [initial]
    termios.tcflush(fd, termios.TCIFLUSH)
    check(not select.select([fd], [], [], .1)[0], "UART was active before entry")
    for i in range(STEPS):
        pc, regs = states[-1]
        expected = rv.step(pc, regs, ref.segment, [], [])
        device.cmd("step")
        actual = device.snapshot()
        check(actual == expected, f"register divergence at step {i}, PC {pc:#x}")
        states.append(actual)
    check(states[-1][0] == STOP, "failed to reach first WFI")
    data = receive(fd, len(ref.expected))
    record = dict(format=FORMAT, source="openocd-single-step+uart0", board=board, serial=serial,
                  started=started, baud=115200, debugger=version, target=TARGET,
                  rom_pc=rom_pc, mstatus=mstatus, identities=ref.identities, before=before.hex(),
                  after=device.read(BASE, len(before)).hex(), stack=device.read(STACK, 48).hex(),
                  uart=data.hex(), states=[[pc, *r] for pc, r in states])
    verify_capture(ref, record)
    return record


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("run", type=Path)
    p.add_argument("--serial", required=True, help="separate RX adapter, e.g. /dev/ttyUSB1")
    p.add_argument("--board", required=True, help="lab inventory label")
    p.add_argument("--out", type=Path, required=True, help="new capture file")
    p.add_argument("--confirm-ram-step", required=True, action="store_true",
                   help="authorize replacing SRAM and stepping this image on the lab board")
    args = p.parse_args()
    check(label_ok(args.board), "invalid board label")
    check(not args.out.exists() and args.out.parent.is_dir(), "choose a new file")
    ref = baseline(args.run)
    with receiver(args.serial) as fd, socket.create_connection(("127.0.0.1", 6666), 5) as sock:
        record = capture(ref, OpenOCD(sock), fd, args.board, args.serial)
    blob = (json.dumps(record, separators=(",", ":")) + "\n").encode()
    with args.out.open("xb") as out:
        out.write(blob)
    print(f"Captured a debugger-paced run. Retain this receipt separately: {digest(blob)}")


if __name__ == "__main__":
    main()
