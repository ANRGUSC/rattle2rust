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

    def test_rom_images(self):
        ports = rows("dev-results") + rows("held-results")
        images = rows("dev-c3") + rows("held-c3")
        unique = set()
        n = 0
        for p, b in zip(ports, images, strict=True):
            self.assertEqual((p["index"], p["source"]), (b["index"], b["source"]))
            for x, y in zip(p["rv32imc"]["results"], b["results"], strict=True):
                for k in ("profile", "calls", "terminal"):
                    self.assertEqual(x[k], y[k])
                self.assertTrue(11232 <= y["bytes"] <= 53536)
                n += y["calls"]
                for k in ("reference", "translated", "trace"):
                    self.assertEqual(len(bytes.fromhex(y[k])), 32)
                unique.update((y["reference"], y["translated"]))
        self.assertEqual((len(unique), n), (800, 18320))

    def test_serial_reader(self):
        import runpy
        import struct

        reader = runpy.run_path(str(P / "ssa/c3/trial.py"))["decode"]
        row = dict(index=9, source="a" * 64)
        data = struct.pack("<II", 3, 0)
        result = dict(profile=0, trace=hashlib.sha256(data).hexdigest())
        record = (
            "R2R begin 009 "
            + row["source"]
            + " p0\n0000000300000000\nR2R end 00000000\n"
        ).encode()
        self.assertEqual(reader(record, row, result, "p"), data)
        for broken in (
            record[:-1],
            record + record,
            record.replace(b"p0", b"c0"),
            record.replace(b"0030", b"0040"),
            record.replace(b"end 0", b"end 1"),
        ):
            with self.assertRaises(ValueError):
                reader(broken, row, result, "p")

    def test_volatile_trials(self):
        survey = rows("uart")
        self.assertEqual(survey["physical_boards"], 0)
        runs = survey["results"]
        self.assertEqual([r["profile"] for r in runs], list(range(4)))
        self.assertEqual([r["prefixes"] for r in runs], [[], [73], [], []])
        self.assertEqual(
            [
                sum(r[k] for r in runs)
                for k in (
                    "pairs",
                    "uploads",
                    "successes_on_first_attempt",
                    "startup_retries",
                    "calls",
                )
            ],
            [400, 800, 631, 209, 18320],
        )
        for j, r in enumerate(runs):
            self.assertEqual(
                r["calls"],
                sum(x["results"][j]["calls"] for x in rows("dev-c3") + rows("held-c3")),
            )
