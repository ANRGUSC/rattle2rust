"""Offline integrity checks for the held-family run."""

import hashlib
import json
import unittest
from pathlib import Path
from espbench.fetch import ROOT, manifest


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Held(unittest.TestCase):
    def test_frozen_program_pipeline(self):
        self.assertEqual(
            digest(ROOT / "frozen.json"),
            "dc588e5c3d8e7b1a5e28dfaf6d5dde6cfc227d30dd4d9b862426e1b0c4666174",
        )
        for name, sha in json.loads((ROOT / "frozen.json").read_text()).items():
            self.assertEqual(digest(ROOT.parent / name), sha, name)

    def test_held_inputs_and_results(self):
        folder = ROOT / "held"
        self.assertEqual(
            digest(folder / "inputs.json"),
            "a4c52be7a6aee91470ee95c5e42e2dedb3df91c59aece095b3f29b946669c84a",
        )
        inputs = json.loads((folder / "inputs.json").read_text())
        self.assertEqual(
            {
                p.name: digest(p)
                for p in folder.iterdir()
                if p.suffix in (".inc", ".rt", ".hpp")
            },
            inputs,
        )
        self.assertEqual(
            digest(folder / "results.json"),
            "805730db47d3176f06dc780c84b5db5e8d218da3d7e9fe52779aaf017ffee2bc",
        )
        results = json.loads((folder / "results.json").read_text())
        blobs = {
            Path(r["path"]).stem: r["blob"]
            for r in manifest["programs"]
            if r["split"] == "held"
        }
        self.assertEqual([r["sketch"] for r in results], sorted(blobs))
        self.assertEqual(sum(row["events"] for row in results), 899)
        self.assertEqual(sum(row["operations"] for row in results), 5662)
        for row in results:
            name = row["sketch"]
            self.assertEqual(row["blob"], blobs[name])
            for suffix in (".inc", ".hpp", ".rt"):
                self.assertIn(name + suffix, inputs)
            self.assertNotIn("error", row)
            self.assertEqual(row["port"], inputs[name + ".rt"])
            self.assertGreater(row["events"], 0)
            self.assertGreater(row["operations"], 0)
            self.assertEqual((row["rv32im"], row["rv32imc"]), ("pass", "pass"))
