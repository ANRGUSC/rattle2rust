"""Fast integrity checks. Rebuilding the traces and proofs is a separate task."""

from collections import Counter
import hashlib
import runpy
import json
from pathlib import Path
import unittest

PROGRAMS = Path(__file__).resolve().parents[1] / "programs"


def read(name):
    return json.loads((PROGRAMS / (name + ".json")).read_bytes())


class ApplicationEvidence(unittest.TestCase):
    def test_frozen_inputs_and_profile_coverage(self):
        self.assertEqual(
            hashlib.sha256((PROGRAMS / "frozen.json").read_bytes()).hexdigest(),
            "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76",
        )
        base = read("image/dev") + read("image/held")
        ready = read("image/ready")
        self.assertEqual([len(read("image/" + s)) for s in ("dev", "held")], [80, 20])
        totals = Counter()
        for i, (src, row, extra) in enumerate(
            zip(read("frozen")["programs"], base, ready, strict=True), 1
        ):
            self.assertEqual((i, i), (row["index"], extra["index"]))
            self.assertEqual((src["path"], src["blob"]), (row["source"], row["blob"]))
            cases = row["cases"] + [extra]
            self.assertEqual([case["profile"] for case in cases], [0, 1, 2])
            self.assertTrue(
                0 < row["visited"] <= extra["combined_visited"] <= row["words"]
            )
            self.assertTrue(0 < extra["visited"] <= extra["combined_visited"])
            self.assertIn(extra["exit"], ("returned", "nonreturning import"))
            if extra["exit"] != "returned":
                self.assertIn(
                    extra["terminal"],
                    [
                        "esp_deep_sleep_start",
                        "esp_deep_sleep",
                        "_ZN8EspClass7restartEv",
                        "abort",
                    ],
                )
                self.assertEqual(extra["terminal"] == "abort", i == 33)
            for case in cases:
                self.assertEqual(case["sketch_words"], row["words"])
                for key in ("trace_sha256", "translation_sha256", "code_sha256"):
                    self.assertEqual(len(bytes.fromhex(case[key])), 32)
                totals["steps"] += case["steps"]
                totals[case["exit"]] += 1
            totals["words"] += row["words"]
            totals["covered"] += extra["combined_visited"]
        self.assertEqual(
            (totals["steps"], totals["words"], totals["covered"]),
            (194135, 38133, 18881),
        )
        self.assertEqual(totals["budget"], 32)
        self.assertEqual(sum(x["exit"] == "returned" for x in ready), 93)

    def test_lean_and_board_reports(self):
        step = read("image/all-observed")["step"]
        for profile, modes, file in (
            ("all", (0, 1), "results"),
            ("ready", (2,), "ready"),
        ):
            obj = read("image/" + profile + "-observed")
            self.assertEqual(obj["step"], step)
            self.assertEqual(
                [(i, m) for i, m, _ in obj["evidence"]],
                [(i, m) for i in range(1, 101) for m in modes],
            )
            self.assertTrue(
                all(len(bytes.fromhex(d)) == 32 for _, _, d in obj["evidence"])
            )
            negative, base = read("image/board/" + file)
            n = 100 * len(modes)
            self.assertTrue(negative["mutated"])
            self.assertFalse(base["mutated"])
            self.assertNotEqual(negative["bank_sha256"], base["bank_sha256"])
            self.assertNotEqual(negative["build_id"], base["build_id"])
            self.assertEqual(
                negative["uart"],
                [
                    f"R2R build {negative['build_id']}",
                    f"R2R begin {n}",
                    "R2R image 0 3",
                ],
            )
            self.assertEqual(
                base["uart"],
                [f"R2R build {base['build_id']}", f"R2R begin {n}"]
                + [f"R2R image {i} 0" for i in range(n)]
                + [f"R2R pass {n}"],
            )

    def test_uart_rejects_partial_or_unrelated_logs(self):
        verify = runpy.run_path(str(PROGRAMS / "image/board/monitor.py"))["verify"]
        negative, base = read("image/board/ready")
        good = "\r\n".join(base["uart"])
        key = base["build_id"]
        self.assertEqual(verify(good, key, n=100), base["uart"])
        for log in [
            good[:-3],
            good.replace(key, negative["build_id"]),
            good.replace("image 71 0", "image 71 3"),
            good + "\n" + good,
            good + "\nGuru Meditation",
            "ESP-ROM:\nESP-ROM:\n" + good,
        ]:
            with self.assertRaises(ValueError):
                verify(log, key, n=100)

    def test_open_images(self):
        files = read("image/open")
        self.assertEqual(len(files), 100)
        self.assertEqual(sum(x["imports"] for x in files), 2245)
        self.assertEqual(sum(x["functions"] for x in files), 762)
        for x, y in zip(files, read("image/dev") + read("image/held"), strict=True):
            for key in ("index", "blob", "words", "imports"):
                self.assertEqual(x[key], y[key])

    def test_standalone_builds(self):
        rows = read("image/board/standalone")
        self.assertEqual([x["index"] for x in rows], list(range(1, 101)))
        self.assertEqual(len({x["build_id"] for x in rows}), 100)
        self.assertEqual([x["index"] for x in rows if x["imports_called"] == 0], [9])
        self.assertEqual(sum(x["imports_called"] for x in rows), 3816)
        for row in rows:
            self.assertTrue(0 < row["application_bytes"] <= 0x3E0000)
            for k in ("build_id", "uart_sha256"):
                self.assertEqual(len(bytes.fromhex(row[k])), 32)

    def test_binary_pairs(self):
        apps = read("finite/pairs")
        fixtures = read("finite/results")
        for app, fixture in zip(apps, fixtures, strict=True):
            self.assertEqual(app["name"], fixture["name"])
            self.assertEqual(app["table"], fixture["table"])
            self.assertEqual(app["cells"], fixture["edges"])
            self.assertEqual(
                (app["difference"], app["changed_argument"]), ("unsat", "sat")
            )
        self.assertEqual(sum(len(x["entries"]) for x in apps), 25)
        self.assertEqual(sum(x["distinct"] for x in apps), 1891)
        wakes = read("wake/binary")
        self.assertEqual(
            [x["name"] for x in wakes], [x["name"] for x in read("wake/states")]
        )
        for app in wakes:
            self.assertEqual(
                (app["difference"], app["changed_delay"]), ("unsat", "sat")
            )

    def test_queue_and_ledger(self):
        queue = read("finite/queue")
        self.assertEqual(
            (queue["difference"], queue["changed_delay"]), ("unsat", "sat")
        )
        self.assertEqual(
            [x["name"] for x in queue["entries"]],
            ["setup", "loop", "producer", "consumer"],
        )
        self.assertEqual(sum(x["cpp"] for x in queue["entries"]), 195)
        self.assertEqual(sum(x["rust"] for x in queue["entries"]), 194)
        render = runpy.run_path(str(PROGRAMS / "ledger.py"))["render"]
        self.assertEqual(render(), (PROGRAMS / "LEDGER.md").read_text())
        self.assertEqual(render().count("| yes |"), 14)

    def test_interleavings(self):
        runs = read("image/interleaved")["cases"]
        self.assertEqual(len(runs), 33)
        self.assertEqual(
            {(r["bytes"], r["quantum"]) for r in runs},
            {
                (n, q)
                for n in [0, 1, 3, 62, 63, 64, 65, 127, 255, 256, 257]
                for q in [1, 17, 127]
            },
        )
        self.assertTrue(all(r["blocked"] > 0 and r["peak"] <= 10 for r in runs))
        for r in runs:
            self.assertEqual(r["messages"], ((r["bytes"] % 256) + 62) // 63)
        self.assertEqual(sum(r["ticks"] for r in runs), 42930)
        self.assertEqual(sum(r["switches"] for r in runs), 14033)

    def test_direct_port_tables(self):
        tables = read("finite/results")
        self.assertEqual(len({t["name"] for t in tables}), 10)
        self.assertEqual(sum(t["edges"] for t in tables), 4247)
        for t in tables:
            self.assertEqual(t["states_including_cold"] * t["inputs"], t["edges"])
            (src,) = [
                p
                for folder in ("touch", "apps")
                if (p := PROGRAMS / folder / (t["name"] + ".rt")).exists()
            ]
            self.assertEqual(hashlib.sha256(src.read_bytes()).hexdigest(), t["port"])
        wakes = read("wake/states")
        self.assertEqual(
            {w["name"] for w in wakes}, {"TouchWakeUp", "TimerWakeUp", "ExternalWakeUp"}
        )
        self.assertEqual(sum(w["events"] for w in wakes), 1170)
        self.assertTrue(all(w["calls"] == w["events"] * 10 for w in wakes))
