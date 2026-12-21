"""Offline integration tests using a real QEMU run, a fake Tcl socket and a PTY."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import struct
import tempfile
import unittest

import capture
import evidence as ev


class SimulatedSocket:
    """Serve QEMU snapshots over a small, strict subset of the OpenOCD protocol."""

    def __init__(self, frames, tx, uart, fault=None):
        self.frames, self.tx, self.uart = frames, tx, uart
        self.fault = fault
        self.ram = bytearray()
        self.reply = b""
        self.index = -1

    def sendall(self, data):
        if self.reply:
            raise AssertionError("unread data")
        expr = re.fullmatch(rb'set status \[catch \{(.*)\} result\]; format "%d:%s" \$status \$result\x1a', data)
        result = self.command(expr[1].decode())
        self.reply = b"0:" + result.encode() + b"\x1a"

    def recv(self, size):
        # Fragment a full snapshot across multiple packets.
        n = min(size, 99)
        part, self.reply = self.reply[:n], self.reply[n:]
        return part

    def command(self, expr):
        if expr == "version":
            return "Open On-Chip Debugger (simulation)"
        if expr in ("target names", "target current"):
            return "esp32" if self.fault == "chip" else "esp32c3"
        if expr == "esp32c3 curstate":
            return "running" if self.fault == "running" else "halted"
        if expr == "get_reg -force {mstatus}":
            return "mstatus 0x8" if self.fault == "interrupt" else "mstatus 0x0"
        if expr.startswith("get_reg "):
            pc, regs = self.frames[max(self.index, 0)]
            if self.index < 0 and self.fault != "rom":
                pc = 0x40000010
            pairs = dict(zip(["pc", *capture.GPRS], [pc, *regs]))
            if self.index == 3 and self.fault == "gpr":
                pairs["s2"] ^= 1
            return "\n".join(f"{key} {word:#x}" for key, word in reversed(pairs.items()))
        if match := re.fullmatch(r"write_memory (0x\w+) 32 \{(.+)\}", expr):
            if int(match[1], 16) != ev.BASE + len(self.ram) or self.index != -1:
                raise AssertionError("write outside contiguous installation")
            for word in match[2].split():
                self.ram.extend(struct.pack("<I", int(word, 16)))
            return ""
        if expr == "read_memory 0x40380000 32 133":
            if self.fault == "ram":
                self.ram[-1] ^= 1
            return " ".join(hex(x) for x, in struct.iter_unpack("<I", self.ram))
        if expr == "set_reg {pc 0x40380000}" and self.index == -1:
            self.index = 0
            return ""
        if expr == "step" and 0 <= self.index < len(self.frames)-1:
            self.index += 1
            if self.index == len(self.frames)-1:
                os.write(self.tx, self.uart)
            return ""
        if expr == "read_memory 0x3fcbffd0 32 12" and self.index == ev.STEPS:
            _, initial = self.frames[0]
            words = [*initial[18:27][::-1], initial[9], initial[8], ev.BASE + 12]
            return " ".join(map(hex, words))
        raise AssertionError(f"unexpected debugger command: {expr}")


@contextmanager
def simulation(frames, uart, fault=None):
    tx, rx = os.openpty()
    try:
        with capture.receiver(os.ttyname(rx)) as fd:
            yield SimulatedSocket(frames, tx, uart, fault), fd
    finally:
        os.close(rx)
        os.close(tx)


class BoardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ref = ev.baseline(cls.run_dir)
        cls.frames = ev.rv.frames((cls.run_dir / "firmware.trace").read_text())
        with simulation(cls.frames, cls.ref.expected) as (sock, fd):
            cls.record = capture.capture(cls.ref, capture.OpenOCD(sock), fd,
                                         "SIMULATED", os.ttyname(fd))
            ev.check(sock.ram == cls.ref.segment and sock.index == ev.STEPS, "simulation")

    def test_receipt(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "simulation.json"
            blob = json.dumps(self.record).encode()
            path.write_bytes(blob)
            result = ev.replay(self.ref, path, ev.digest(blob))
            self.assertIs(result["hardware_attested"], False)
            self.assertEqual((result["transitions"], result["uart_stores"]), (815, 160))
            path.write_bytes(blob + b" ")
            with self.assertRaisesRegex(ValueError, "digest"):
                ev.replay(self.ref, path, ev.digest(blob))
            with self.assertRaisesRegex(ValueError, "duplicate"):
                ev.decode_json(b'{"source":"QEMU","source":"other"}')

    def test_provenance_and_readbacks(self):
        for key, value in [
            ("hardware_attested", True), ("source", "QEMU"), ("board", ""),
            ("target", "esp32c6"), ("rom_pc", ev.BASE), ("mstatus", 8),
            ("serial", "stdout"), ("baud", 9600), ("started", "2026-01-01"),
            ("before", ""), ("after", ""), ("stack", "ff" * 48),
            ("uart", self.record["uart"][:-2] + "00"),
            ("uart", self.record["uart"][:-2]), ("uart", self.record["uart"] + "00"),
            ("states", self.record["states"][:-1])
        ]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                ev.verify_capture(self.ref, {**self.record, key: value})
        for key in self.ref.identities:
            changed = {**self.ref.identities, key: "0" * 64}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "baseline"):
                ev.verify_capture(self.ref, {**self.record, "identities": changed})

    def test_altered_register_and_pc(self):
        for index, column in [(25, 0), (815, 18)]:
            rows = [row.copy() for row in self.record["states"]]
            rows[index][column] ^= 1
            with self.assertRaisesRegex(ValueError, "state mismatch"):
                ev.verify_capture(self.ref, {**self.record, "states": rows})

    def test_stop_on_divergence(self):
        for fault, message, last in [
            ("chip", "exactly one", -1), ("running", "halted", -1),
            ("rom", "ROM", -1), ("interrupt", "interrupts", -1),
            ("ram", "RAM differs", -1), ("gpr", "divergence", 3),
            ("extra", "extra UART", 815)
        ]:
            with self.subTest(fault=fault), simulation(
                    self.frames, self.ref.expected + b"!", fault) as (sock, fd):
                with self.assertRaisesRegex(ValueError, message):
                    capture.capture(self.ref, capture.OpenOCD(sock), fd, "SIMULATED", os.ttyname(fd))
                self.assertEqual(sock.index, last)
                if fault in ("chip", "running", "rom", "interrupt"):
                    self.assertFalse(sock.ram)

    def test_altered_baseline(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("firmware.elf", "report.json", "loop.json", "firmware.uart", "firmware.trace"):
                (root / name).write_bytes((self.run_dir / name).read_bytes())
            for name, old, new, error in [
                ("firmware.elf", b"ELF", b"elf", "ELF digest"),
                ("report.json", ev.KERNEL.encode(), b"0"*64, "source digest"),
                ("loop.json", ev.ELF.encode(), b"0"*64, "different ELF"),
                ("loop.json", b'"readings": 12', b'"layout": {}, "readings": 12', "layout"),
                ("firmware.uart", b"END", b"end", "QEMU UART"),
                ("firmware.trace", b"x17/a7", b"x99/a7", "pre-state")
            ]:
                path = root / name
                data = path.read_bytes()
                self.assertIn(old, data)
                path.write_bytes(data.replace(old, new, 1))
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, error):
                    ev.baseline(root)
                path.write_bytes(data)
            path = root / "loop.json"
            altered = {**json.loads(path.read_bytes()), "layout": {}}
            path.write_text(json.dumps(altered))
            with self.assertRaisesRegex(ValueError, "layout"):
                ev.baseline(root)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run_dir", type=Path)
    BoardTests.run_dir = parser.parse_args().run_dir
    unittest.main(argv=[__file__], verbosity=2)
