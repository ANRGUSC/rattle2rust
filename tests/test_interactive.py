"""Join the published proof records to the independently generated binaries."""

import hashlib, json, unittest
from pathlib import Path

P = Path(__file__).resolve().parents[1] / "programs"


def rows(name):
    return json.loads((P / (name + ".json")).read_bytes())


class InteractionCertificates(unittest.TestCase):
    def test_binary_chain(self):
        direct = rows("io/results")
        pairs = rows("finite/pairs")
        self.assertEqual(
            [(r["name"], r["image"]) for r in direct],
            [(r["name"], r["image"]) for r in pairs],
        )
        self.assertEqual(sum(x["states"] for x in direct), 2350)
        self.assertEqual(sum(x["edges"] for x in direct), 4604)
        for x in direct + rows("pulses/results"):
            self.assertTrue(x["mutation_rejected"])
            self.assertGreaterEqual(x["edges"], x["states"])
            self.assertIn(0, x["codes"])
            for key in ["lifted", "image"]:
                self.assertEqual(len(bytes.fromhex(x[key])), 32)

    def test_pulses(self):
        src = rows("frozen")["programs"]
        pulses = rows("pulses/results")
        self.assertEqual([x["index"] for x in pulses], [3, 32, 79])
        self.assertEqual(
            [sum(x[k] for x in pulses) for k in ["states", "edges", "events", "calls"]],
            [834, 987, 168, 23190],
        )
        for x in pulses:
            name = Path(src[x["index"] - 1]["path"]).stem
            self.assertEqual(name, x["name"])
            self.assertEqual(
                hashlib.sha256(
                    (P / "pulses" / (name + ".rt")).read_bytes()
                ).hexdigest(),
                x["port"],
            )
        self.assertIn(977, pulses[1]["codes"])
        self.assertIn(983, pulses[2]["codes"])
