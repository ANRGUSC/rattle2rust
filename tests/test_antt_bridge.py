"""Opt in with ANTT2LEAN_TEST=1 after installing the optional toolchain."""

import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from r2r.antt_bridge import frozen, project, main


class BridgeTests(unittest.TestCase):
    def test_signatures(self):
        items = frozen()
        self.assertEqual(len(items), 14)
        source = project(items)
        self.assertEqual(source.count("abbrev pub "), 28)
        self.assertIn("checks_relation result x = (result ≡ x * 3 + 8)", source)
        self.assertIn("latter_domain first second = (first ≡ true)", source)

    @unittest.skipUnless(
        os.getenv("ANTT2LEAN_TEST") == "1", "requires AnTT, antt2lean and Lean"
    )
    def test_kernel_and_mismatch(self):
        from antt2lean.check import check_file

        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            main(["--both", "--out", tmp])
            text = (out / "Contracts.lean").read_text()
            # Preserve the exported definitions and alter the independent formula.
            old = "(nTimes (nRef 1) (nLit 3)) (nLit 8)"
            self.assertEqual(text.count(old), 1)
            mutant = out / "Mutant.lean"
            mutant.write_text(text.replace(old, old[:-2] + "9)"))
            errors = [d for d in check_file(mutant) if d["severity"] == "error"]
            start = text[: text.index("theorem checks_relation_agrees")].count("\n") + 1
            end = (
                text[: text.index("#print axioms checks_relation_agrees")].count("\n")
                + 1
            )
            self.assertTrue(
                any(start <= d["pos"]["line"] < end for d in errors), errors
            )


if __name__ == "__main__":
    unittest.main()


class LauncherTests(unittest.TestCase):
    def test_bridge_help_without_optional_toolchain(self):
        import subprocess

        launcher = Path(__file__).resolve().parents[1] / "rattle2rust"
        help_text = subprocess.check_output([launcher, "antt2lean", "--help"], text=True)
        self.assertIn("rattle2rust antt2lean", help_text)
        self.assertIn("--both", help_text)
