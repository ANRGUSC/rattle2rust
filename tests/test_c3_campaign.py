"""Check witness joins and exercise the UART gates without a cross toolchain."""

import hashlib
from pathlib import Path
import runpy
import unittest

P = Path(__file__).resolve().parents[1] / "programs"
uart = runpy.run_path(str(P / "board/capture.py"))
read = uart["read"]


class C3Campaign(unittest.TestCase):
    def test_witnesses(self):
        cases = list(uart["cases"]())
        self.assertEqual(len(cases), 111)
        self.assertEqual(
            [r["index"] for k, r, _ in cases if k == "aot"], list(range(1, 101))
        )
        self.assertEqual(len({row["build_id"] for _, row, _ in cases}), 111)
        src = read("frozen")["programs"]
        ports = read("storage/certificates")
        board = read("storage/c3/flash")
        self.assertEqual(len(ports), 10)
        self.assertEqual(sum(src[x["index"] - 1]["split"] == "dev" for x in ports), 8)
        self.assertEqual(sum(x["calls"] for x in ports), 67149)
        self.assertEqual(sum(x["events"] for x in ports), 210)
        self.assertEqual(sum(x["operations"] for x in board), 18207)
        self.assertEqual(sum(x["bulk_written"] for x in board), 5 << 20)
        self.assertEqual(sum(x["bulk_read"] for x in board), 3 << 20)
        for a, b in zip(ports, board, strict=True):
            p = src[a["index"] - 1]
            self.assertEqual(
                (a["index"], a["name"], a["port"]), (b["index"], b["name"], b["source"])
            )
            self.assertEqual((Path(p["path"]).stem, p["blob"]), (a["name"], a["blob"]))
            raw = (P / "storage" / (a["name"] + ".rt")).read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), a["port"])
            self.assertTrue(a["mutation_rejected"])
            self.assertEqual(a["inputs"], 8)
        life = read("storage/c3/lifetime")
        self.assertEqual(
            (life["observed"], life["expected"]), ("OBS 937 7 0 0", "OBS 937 7 0 13")
        )

    def test_queue(self):
        row = read("rtos/results")
        self.assertEqual(
            (row["cases"], row["messages"], row["bytes_consumed"]),
            (2050, 11438, 656381),
        )
        self.assertEqual(
            (row["unbounded_left"], row["cap63_left"]),
            (sum(n - n % 256 for n in range(1024)), 0),
        )
        self.assertEqual([r["peak"] for r in row["saturation"]], [10, 10])
        for k, r, _ in uart["cases"]():
            if k == "queue":
                with self.assertRaises(ValueError):
                    uart["verify"](
                        k,
                        r,
                        f'ESP-ROM:esp32c3\nQUEUE {r["build_id"]}\nAPP done 2050\n'.encode(),
                    )

    def test_capture_mutants(self):
        obs = ["OBS 948 1 0 0"]
        records = ["STORAGE x", *obs, "FILE /a 0 0 42", "APP done 0 0"]
        row = dict(
            index=1,
            build_id="x",
            operations=1,
            trace_sha256=uart["digest"](obs),
            bulk_written=0,
            bulk_read=0,
            after_remount=records[2:3],
        )
        log = ("\n".join(["ESP-ROM:esp32c3", *records]) + "\n").encode()
        verify = uart["verify"]
        self.assertEqual(verify("storage", row, log)["origin"], "unverified")
        for changed in (
            log + log,
            log[:-1],
            log.replace(b"948", b"949"),
            log.replace(b"42", b"0"),
            log.replace(b"STORAGE x", b"STORAGE z"),
            log + b"FAIL \n",
        ):
            with self.assertRaises(ValueError):
                verify("storage", row, changed)
