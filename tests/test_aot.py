"""Regression checks on the frozen per-program AOT records. Solver reruns are separate."""

import json
from pathlib import Path
import runpy
import unittest

HERE = Path(__file__).resolve().parents[1] / "programs"
EMIT = runpy.run_path(str(HERE / "aot/emit.py"))


def read(path):
    return json.loads((HERE / (path + ".json")).read_bytes())


class AOT(unittest.TestCase):
    def test_all_operations_are_pinned(self):
        ops = EMIT["FORMS"]
        self.assertEqual(len({EMIT["name"](*x) for x in ops}), 42)
        self.assertEqual(
            "".join(EMIT["operation"](*x) for x in ops),
            (HERE / "aot/Ops.rt").read_text(),
        )
        for bad in (15 << 15, 33 << 15 | 1, 1 << 22, 1 << 21 | 18 << 15, 19 << 15 | 1):
            with self.assertRaises(ValueError):
                EMIT["leaf"]((0, bad, 0))
        with self.assertRaises(ValueError):
            EMIT["generate"]([])

    def test_tree_boundaries(self):
        entry, parts = EMIT["generate"]([[0, 0, 0]] * 192 + [[0, 2097154, 524288]])
        self.assertEqual(len(parts), 2)
        self.assertIn("if p<66304{part0(s,p);}else{part1(s,p);}", entry)
        self.assertIn("p >= 66308", entry)
        self.assertEqual(parts[0].count("add(s,0,0,0,0);"), 192)
        self.assertIn("addi(s,2,0,0,524288);", parts[1])

    def test_every_image(self):
        def both(suffix):
            a, b = [read("aot/" + group + suffix) for group in ("dev", "held")]
            self.assertEqual([len(a), len(b)], [80, 20])
            return a + b

        builds, runs, proofs = both(""), both("-c3"), both("-machine")
        for i, (row, boot, proof, ref, old) in enumerate(
            zip(
                builds,
                runs,
                proofs,
                read("image/ready"),
                read("image/board/standalone"),
                strict=True,
            ),
            1,
        ):
            for record in (row, boot, proof, ref, old):
                self.assertEqual(i, record["index"])
            for key in ("sketch_words", "steps", "trace_sha256"):
                self.assertEqual(row[key], ref[key])
            for record in (row, boot, proof):
                for key, v in record.items():
                    if key.endswith("sha256") or key == "build_id":
                        self.assertEqual(len(bytes.fromhex(v)), 32)
            self.assertEqual(row["total_words"], proof["words"])
            self.assertTrue(proof["mutation_rejected"])
            self.assertTrue(0 < proof["max_steps"] <= 512)
            self.assertGreaterEqual(proof["paths"], proof["words"])
            self.assertEqual(boot["imports_called"], old["imports_called"])
            self.assertEqual(boot["imports_called"] == 0, i == 9)
            self.assertNotEqual(boot["build_id"], old["build_id"])
        self.assertEqual(sum(r["sketch_words"] for r in builds), 38133)
        self.assertEqual(sum(r["total_words"] for r in builds), 57672)
        self.assertEqual(sum(r["steps"] for r in builds), 63018)
        self.assertEqual(sum(r["paths"] for r in proofs), 77041)
        self.assertEqual(sum(r["imports_called"] for r in runs), 3816)
        self.assertEqual(len({r["source_sha256"] for r in builds}), 100)
