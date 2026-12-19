import hashlib, json, unittest
from pathlib import Path
from unittest.mock import patch
from espbench.fetch import ROOT, dev, manifest, fetch
from r2r.program import lower


class Programs(unittest.TestCase):
    def test_partition(self):
        rows = manifest["programs"]
        self.assertEqual(
            hashlib.sha256((ROOT / "programs.json").read_bytes()).hexdigest(),
            "60e4b2df44407c3c43cdd9a68649512463edc97e6d1d42b4a738646f8b3affb2",
        )
        held = [r for r in rows if r["split"] == "held"]
        self.assertEqual((len(dev), len(held)), (80, 20))
        self.assertEqual(len({r["blob"] for r in rows}), 100)
        self.assertTrue(
            {r["family"] for r in dev}.isdisjoint({r["family"] for r in held})
        )
        with self.assertRaises(ValueError):
            fetch(held[0])

    def test_traces(self):
        results = json.loads((ROOT / "results.json").read_text())
        ports = sorted((ROOT / "ports").glob("*.rt"))
        self.assertEqual([r["sketch"] for r in results], [p.stem for p in ports])
        for p, r in zip(ports, results):
            self.assertEqual(
                [d["blob"] for d in dev if Path(d["path"]).stem == p.stem], [r["blob"]]
            )
            self.assertEqual(hashlib.sha256(p.read_bytes()).hexdigest(), r["port"])
            self.assertGreater(r["events"], 0)
            self.assertGreater(r["operations"], 0)
            self.assertEqual((r["rv32im"], r["rv32imc"]), ("pass", "pass"))

    @patch("r2r.program.grammar")
    def test_program_restrictions(self, grammar):
        for forbidden in (
            "unsafe {}",
            "include!(x)",
            "extern {}",
            "mod secret;",
            "#[link]",
        ):
            with self.assertRaises(ValueError):
                lower("pub fn program() {" + forbidden + "}", ROOT)
        grammar.assert_not_called()

    def test_partial_reference_is_separate(self):
        records = json.loads((ROOT / "partial/results.json").read_text())
        self.assertEqual(
            [r["reference"] for r in records],
            ["original_size_error_only", "repaired_three_records"],
        )
        expected = hashlib.sha256(
            (ROOT / "partial/Prefs2Struct.rt").read_bytes()
        ).hexdigest()
        self.assertTrue(
            all(
                r["port"] == expected and r["rv32im"] == r["rv32imc"] == "pass"
                for r in records
            )
        )
        self.assertEqual(
            {p.stem for p in (ROOT / "ports").glob("*.rt")} | {"Prefs2Struct"},
            {Path(r["path"]).stem for r in dev},
        )
