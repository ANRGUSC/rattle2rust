"""Offline checks for denominator drift and stale generated projections."""

import hashlib
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "programs"


def read(path):
    return json.loads(path.read_text())


class TestPrograms(unittest.TestCase):
    def test_expansion(self):
        old = read(ROOT / "espbench/programs.json")["programs"]
        rows = read(HERE / "frozen.json")["programs"]
        self.assertEqual(len(rows), 100)
        for field in ("blob", "path"):
            keys = {row[field] for row in rows}
            self.assertEqual(len(keys), 100)
            self.assertFalse(keys.intersection(row[field] for row in old))
        dev, held = (
            {r["family"] for r in rows if r["split"] == s} for s in ("dev", "held")
        )
        self.assertTrue(dev.isdisjoint(held))
        self.assertEqual(len(dev | held), 38)
        for split, expected in (("dev", 80), ("held", 20)):
            results = read(HERE / (split + ".json"))
            self.assertEqual(len(results), expected)
            self.assertEqual(
                [r["path"] for r in results],
                [r["path"] for r in rows if r["split"] == split],
            )
            for r in results:
                file = HERE / "control" / split / (r["name"] + ".rt")
                self.assertEqual(
                    hashlib.sha256(file.read_bytes()).hexdigest(), r["port"]
                )
                self.assertEqual(r["calls"], 2 * r["nodes"])
                self.assertEqual(r["events"], 4 * r["nodes"] + 2)

    def test_proof_inputs(self):
        states = read(HERE / "states.json")
        self.assertEqual(len(states), 100)
        self.assertEqual(
            {r["name"] for r in states}, set(read(HERE / "witnesses.json"))
        )
        banks = read(HERE / "segments.json")
        self.assertEqual(len(banks), 211)
        for study, file in (
            ("sem", "states.json"),
            ("touch", "touch/states.json"),
            ("apps", "apps/states.json"),
            ("control/dev", "dev.json"),
            ("control/held", "held.json"),
        ):
            results = read(HERE / file)
            self.assertEqual(
                {x["name"] for x in results},
                {k for k, v in banks.items() if v["study"] == study},
            )
            for r in results:
                self.assertTrue(0 < banks[r["name"]]["transitions"] <= r["events"])

    def test_native(self):
        native = read(HERE / "native.json")
        rows = native["cases"]
        self.assertEqual(
            [r["path"] for r in rows],
            [r["path"] for r in read(HERE / "frozen.json")["programs"]],
        )
        for r in rows:
            self.assertEqual(r["linked"], r["status"] in {"empty", "default"})
            if r["status"] == "large":
                self.assertTrue(r["large"]["linked"])
                self.assertLessEqual(r["large"]["bytes"], 3145728)
        self.assertEqual(sum(r["status"] in {"default", "large"} for r in rows), 69)
