"""Check the recorded C3 transcript and ensure malformed observations are rejected."""

import json
import unittest

from run import HERE, observe, sha, verify


OBS = HERE / "observed"
C3 = json.loads((OBS / "esp32c3.json").read_text())
SYMBOLS = {name: C3["checkpoints"]["symbols"][name]
           for name in ("mark_heads", "allocation_exhausted", "oom_wait")}
CPU = (OBS / "registers.txt").read_text()
UART = (OBS / "uart.txt").read_text().splitlines()


class Controls(unittest.TestCase):
    def test_recorded_execution(self):
        self.assertEqual(C3["sha256"]["registers.log"], sha(OBS / "registers.txt"))
        self.assertEqual(C3["sha256"]["uart.txt"], sha(OBS / "uart.txt"))
        self.assertEqual(observe(CPU, SYMBOLS), C3["checkpoints"])
        summary = verify(UART, C3["arena_bytes"], True)
        self.assertEqual(summary, {name: C3[name] for name in summary})

    def test_missing_wfi(self):
        with self.assertRaisesRegex(ValueError, "checkpoints"):
            observe(CPU.rsplit(" pc ", 1)[0], SYMBOLS)

    def test_mutated_registers(self):
        for old, new in (("x10/a0   00010000", "x10/a0   00008000"),
                         ("x11/a1   00040000", "x11/a1   00020000"),
                         ("x10/a0   0000000c", "x10/a0   0000000d"),
                         ("x12/a2   00014000", "x12/a2   00044000")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                observe(CPU.replace(old, new), SYMBOLS)

    def test_dropped_or_reordered_case(self):
        with self.assertRaisesRegex(ValueError, "missing execution"):
            verify(UART[:1] + UART[2:], C3["arena_bytes"], True)
        with self.assertRaisesRegex(ValueError, "order"):
            verify([UART[0], UART[2], UART[1], *UART[3:]], C3["arena_bytes"], True)

    def test_false_success(self):
        with self.assertRaisesRegex(ValueError, "wrong failure"):
            verify(UART[:-2] + ["OK", "END"], C3["arena_bytes"], True)


if __name__ == "__main__":
    unittest.main()
