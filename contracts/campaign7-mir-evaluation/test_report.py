"""Negative controls for frozen result auditing."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
BASE = json.loads((HERE / "evidence/report.json").read_text())


class ReportControls(unittest.TestCase):
    def check(self, obj, ok):
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / "report.json"
            p.write_text(json.dumps(obj))
            proc = subprocess.run([sys.executable, str(HERE / "check_report.py"), str(p)],
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertEqual(proc.returncode == 0, ok, proc.stdout)

    def test_accepted(self):
        self.check(BASE, True)

    def test_missing_manifest(self):
        trial = copy.deepcopy(BASE)
        row = next(r for r in trial["rows"] if r["normalization_status"] == "kernel-checked")
        del row["manifest_sha256"]
        self.check(trial, False)

    def test_false_certificate(self):
        trial = copy.deepcopy(BASE)
        row = next(r for r in trial["rows"] if r["adapter_status"] == "rejected")
        row["normalization_status"] = "kernel-checked"
        self.check(trial, False)

    def test_taxonomy_mutation(self):
        trial = copy.deepcopy(BASE)
        row = next(r for r in trial["rows"] if r.get("reason"))
        row["reason"] = "different failure"
        self.check(trial, False)


if __name__ == "__main__":
    unittest.main()
