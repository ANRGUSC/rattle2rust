import json, subprocess, sys, unittest, zipfile
import z3 as z
from diverse.binding import bind
from diverse.images import HERE
from diverse.machine import execute
from diverse.specifications import signal


class Diverse(unittest.TestCase):
    def test_evidence(self):
        subprocess.run([sys.executable, str(HERE / "archive.py")], check=True)

    def test_edited_program(self):
        with zipfile.ZipFile(HERE / "certificates.zip") as bundle:
            folder = zipfile.Path(bundle) / "signal"
            row = json.loads((folder / "decode.json").read_text())[0]
            elf = folder / "app_abs_rv32im.elf"
            module = (folder / "rv32im.lean").read_text()
            bind(elf, row, module)
            x = z.BitVec("x", 32)
            expected = signal("abs", x, z.BitVecVal(0, 32), z.BitVecVal(0, 32))

            def status():
                s = z.Solver()
                s.add(execute(row["ops"], [x]) != expected)
                return s.check()

            self.assertEqual(status(), z.unsat)
            row["ops"][0][-1] = 127  # discard sign bit
            with self.assertRaisesRegex(ValueError, "decode mismatch"):
                bind(elf, row, module)
            self.assertEqual(status(), z.sat)

    def test_cycle(self):
        with self.assertRaisesRegex(ValueError, "cycle"):
            execute([[0, "jal", 0, 0]], [])
