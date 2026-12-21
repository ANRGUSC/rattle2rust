"""Structural negative controls. Synthetic headers never enter a production export."""

from pathlib import Path
import tempfile
import unittest

from evidence import FAMILIES, export_objects, metadata, verdict_args
from export import capture
from replay import cache_order


ARGS = ["build/rattle", "verdict", "--crate-name", "round_trip", "--checked-logic", "logic",
        "--output", "bin/examples/zlib/round_trip/round_trip.verdict", "--whole-program",
        "-O3", "--no-fallback", "bin/examples/zlib/format/format.typing",
        "bin/examples/zlib/zip/zip.typing", "bin/examples/zlib/variants/lean_zip/codec.typing",
        "bin/examples/zlib/round_trip/round_trip.theorem"]


def action(args):
    return {"mnemonic": "RattleVerdict", "arguments": args}


def example(module):
    return (f"--@ antt-checked 98\n--@ module {module}\n--@ holes []\n--@ items 1\n"
            "--@ import test.fixture - -\n--@ body 1\nX").encode()


class Controls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "out"
        self.out.mkdir()

    def test_unchecked_or_ambiguous_actions(self):
        self.assertEqual(verdict_args([action(ARGS)]), ARGS)
        for bad in ("--unproved", "--axiom", "--trial", "--only", "--mir", "--image"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                verdict_args([action([*ARGS, bad])])
        for index in (1, 3, 7, 8, 9, 10, 11, 12, 13, 14):
            with self.subTest(index=index), self.assertRaises(ValueError):
                verdict_args([action(ARGS[:index] + ["wrong"] + ARGS[index+1:])])
        with self.assertRaises(ValueError):
            verdict_args([action(ARGS)] * 2)

    def test_bad_headers(self):
        path = self.root / "test.oantt"
        data = example("test")
        path.write_bytes(data)
        self.assertEqual(metadata(path)["imports"], ["test.fixture"])
        for invalid in (data[:-1], data.replace(b"98", b"97"), data.replace(b"[]", b"[1]"),
                        b"--@ refused []\n" + data, b"--@ skipped []\n" + data):
            path.write_bytes(invalid)
            with self.assertRaises(ValueError):
                metadata(path)

    def test_missing_obligations(self):
        cache = self.root / "examples/zlib/round_trip/round_trip.theorem.cache"
        cache.mkdir(parents=True)
        for family in FAMILIES:
            (cache / (family + ".oantt")).write_bytes(example(family))
        records = export_objects(self.root, self.out)
        self.assertEqual(len(records), len(FAMILIES))
        (cache / "Rattle-round_trip-crate-needs.oantt").unlink()
        with self.assertRaisesRegex(ValueError, "crate-needs"):
            export_objects(self.root, self.out)

    def test_replay_uses_resolved_variant_and_theorem_order(self):
        prefix = "bazel-out/k8-fastbuild/bin"
        bin_dir = self.root / prefix
        args = [arg.replace("bin/", prefix + "/") for arg in ARGS]
        args[args.index("logic")] = prefix + "/bazel/checked_linux_logic"
        first = bin_dir / "bazel/checked_linux_logic"
        first.mkdir(parents=True)
        for word in args[-4:]:
            artifact = self.root / word
            artifact.parent.mkdir(parents=True)
            artifact.touch()
            for suffix in (("contracts", "theorem", "typing") if word.endswith("typing")
                           else ("theorem", "verdict")):
                artifact.with_suffix("." + suffix + ".cache").mkdir()
        caches = cache_order(bin_dir, args)
        self.assertEqual(caches[0], first)
        self.assertEqual(caches[-1].name, "round_trip.verdict.cache")
        self.assertEqual(caches[-3].name, "codec.typing.cache")
        caches[-3].rmdir()
        with self.assertRaisesRegex(ValueError, "missing cache"):
            cache_order(bin_dir, args)

    def test_swapped_executable(self):
        for name in ("format", "zip", "round_trip"):
            base = self.root / "examples/zlib" / name
            base.mkdir(parents=True)
            for suffix in (".contracts", ".theorem", ".typing", ".verdict", ""):
                (base / (name + suffix)).write_bytes((name + suffix).encode())
        with self.assertRaisesRegex(ValueError, "differs from verdict"):
            capture(self.root, self.out)


if __name__ == "__main__":
    unittest.main()
