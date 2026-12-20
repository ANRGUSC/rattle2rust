"""Check benchmark identity, first attempts and both translated targets offline."""

import hashlib
import json
from pathlib import Path
import unittest

P = Path(__file__).resolve().parents[1] / "programs"


def rows(tag):
    return json.loads((P / "ssa" / (tag + ".json")).read_bytes())


class TypedApplicationTests(unittest.TestCase):
    def test_provenance(self):
        raw = (P / "frozen.json").read_bytes()
        self.assertEqual(
            hashlib.sha256(raw).hexdigest(),
            "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76",
        )
        data = json.loads(raw)["programs"]
        ir = rows("dev-ir") + rows("held-ir")
        ports = rows("dev-results") + rows("held-results")
        self.assertEqual(len(ports), 100)
        self.assertEqual(len({p["source"] for p in ports}), 100)
        for i, (s, a, b) in enumerate(zip(data, ir, ports, strict=True), 1):
            self.assertEqual(
                (i, s["blob"], Path(s["path"]).stem), (a["index"], a["blob"], a["name"])
            )
            self.assertEqual((i, a["ir"], a["name"]), (b["index"], b["ir"], b["name"]))
            self.assertGreater(b["visited"], 0)
            self.assertLessEqual(4 * b["visited"], b["rv32im"]["cpp_bytes"])
            self.assertGreaterEqual(b["functions"], 2)
        self.assertEqual(
            [
                sum(r[k] for r in ports)
                for k in ("functions", "blocks", "operations", "visited")
            ],
            [684, 3060, 16411, 19787],
        )

    def test_initial_attempt(self):
        first = rows("held-first")
        self.assertEqual(
            [r for r in first if "error" in r],
            [dict(index=83, error="incomplete ready case")],
        )
        self.assertEqual(
            [
                x["index"]
                for x, y in zip(first, rows("held-results"), strict=True)
                if x != y
            ],
            [83],
        )

    def test_transcripts(self):
        ports = rows("dev-results") + rows("held-results")
        for arch in ("rv32im", "rv32imc"):
            prefixes = []
            calls = [0] * 4
            for p in ports:
                i = p["index"]
                m = p[arch]
                self.assertTrue(m["mutant_rejected"])
                self.assertEqual(set(m["text"]), {".cpp", ".translated", ".text"})
                for digest in [
                    *m["text"].values(),
                    p["source"],
                    p["model"],
                    p["pc_sha256"],
                ]:
                    self.assertEqual(len(bytes.fromhex(digest)), 32)
                self.assertEqual([r["profile"] for r in m["results"]], list(range(4)))
                for r in m["results"]:
                    calls[r["profile"]] += r["calls"]
                    self.assertEqual(len(bytes.fromhex(r["trace"])), 32)
                    self.assertEqual(r["calls"] == 0, i == 9)
                    if r["terminal"] == "return":
                        self.assertEqual(r["states"], 4)
                    elif r["terminal"] == "prefix":
                        prefixes.append((i, r["profile"], r["calls"]))
                    else:
                        self.assertIn(
                            r["terminal"],
                            (
                                "abort",
                                "esp_deep_sleep_start",
                                "esp_deep_sleep",
                                "_ZN8EspClass7restartEv",
                            ),
                        )
            self.assertEqual(prefixes, [(73, 1, 2048)])
            self.assertEqual(calls, [3817, 7079, 3831, 3593])

    def test_symbolic_validation(self):
        from collections import Counter

        ports = rows("dev-results") + rows("held-results")
        checks = rows("dev-static") + rows("held-static")
        for p, c in zip(ports, checks, strict=True):
            for key in ("index", "ir", "source"):
                self.assertEqual(p[key], c[key])
            self.assertEqual(p["blocks"], c["terms"])
            self.assertEqual(len(bytes.fromhex(c["graph"])), 32)
            self.assertEqual(len(c["rejected"]), len(set(c["rejected"])))
            self.assertIn("handler", c["rejected"])
        self.assertEqual(
            [
                sum(c[k] for c in checks)
                for k in ("ops", "terms", "edges", "phi_writes", "queries", "solver")
            ],
            [13094, 3060, 3781, 728, 55506, 508],
        )
        self.assertEqual(
            Counter(m for c in checks for m in c["rejected"]),
            dict(
                handler=100,
                service=99,
                argument=99,
                arithmetic=87,
                condition=90,
                target=94,
                phi=63,
            ),
        )
