"""Negative controls for the evaluation fixture, not the compiler proofs."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from freeze import ROOT, MANIFEST, validate


class RosterTests(unittest.TestCase):
    def setUp(self):
        self.frozen = json.loads(MANIFEST.read_text())

    def test_clean(self):
        validate(ROOT, self.frozen)

    def test_reject_swapped_assignments(self):
        corrupt = copy.deepcopy(self.frozen)
        programs = corrupt["programs"]
        first = next(p for p in programs if p["split"] == "development")
        second = next(p for p in programs if p["split"] == "held-out")
        first["split"], second["split"] = second["split"], first["split"]
        with self.assertRaises(ValueError):
            validate(ROOT, corrupt)

    def test_reject_source_drift_even_in_comment(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            shutil.copytree(ROOT / "diverse/src", root / "diverse/src")
            shutil.copy(ROOT / "diverse/benchmark.tsv", root / "diverse")
            source = root / "diverse/src/signal.rt"
            source.write_bytes(source.read_bytes() + b"\n// drift\n")
            with self.assertRaises(ValueError):
                validate(root, self.frozen)


if __name__ == "__main__":
    unittest.main()
