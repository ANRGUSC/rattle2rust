"""Fast fail-closed tests. The full CLI separately runs both proof assistants."""

import unittest
import json
import hashlib
from dataclasses import replace
from contracts.core import B, N, P, Contract, Term, node, ref, literal
from contracts.core.equations import common_equations
from contracts.antt import LANGUAGE as ANTT, theorems
from contracts.lean import LANGUAGE as LEAN
from frontends.rattle.contracts import Clause, elaborate
from frontends.rattle.suite import ROOT, REPO, suite
from r2r.front import parse


class Contracts(unittest.TestCase):
    def test_signature(self):
        top = node("pTop")
        c = Contract((N, B), N, top, node("pEqN", ref(0, N), ref(1, N)), "total")
        self.assertEqual(c.post.text(), "(pEqN (nRef 0) (nRef 1))")
        for changes in [
            dict(pre=c.post),
            dict(inputs=(B,)),
            dict(result=B),
            dict(mode="unknown"),
            dict(post=ref(1, N)),
            dict(inputs=()),
        ]:
            with self.assertRaises(ValueError):
                replace(c, **changes)

    def test_terms(self):
        for f in [
            lambda: literal(True),
            lambda: literal(-1),
            lambda: ref(0, P),
            lambda: Term("eval"),
            lambda: node("bNeg", literal(1)),
            lambda: node("pEqB", ref(0, B)),
            lambda: node("nPick", node("bYes"), literal(1), literal(2)),
        ]:
            with self.assertRaises(ValueError):
                f()

    def test_grammar(self):
        env = {"x": ref(1, N), "p": ref(2, B)}
        for text in [
            "x",
            "result ≡ 1",
            "x ≡ 1 garbage",
            "(x ≤ 3",
            "p ≡ 2",
            "mystery x",
            "x < 1 < 2",
            "p ↔ p",
            "x ≤ -1",
            "x = 2",
        ]:
            with self.assertRaises(ValueError):
                Clause(text, env).read()
        self.assertEqual(
            Clause("x ≡ x + 8 / 2 * 3", env).read().text(),
            "(pEqN (nRef 1) (nPlus (nRef 1) (nTimes (nDiv (nLit 8) (nLit 2)) (nLit 3))))",
        )

    def test_keep_raw(self):
        src = "fn f(x: u32) -> u32 requires { x <  1000 } ensures { result ≡ x } { x }"
        b = elaborate(parse(src)[0], src, "partial")
        changed = replace(b.contract, pre=node("pLt", ref(1, N), literal(999)))
        text = theorems(b, changed)
        self.assertIn("(x <  1000) ↔", text)
        self.assertIn("(nLit 999)", text)

    def test_interpreters(self):
        a, l = ANTT.read_text(), LEAN.read_text()
        self.assertEqual(len(common_equations(a, l)), 21)
        with self.assertRaises(ValueError):
            common_equations(a, l.replace("a + number", "a - number"))
        with self.assertRaises(ValueError):
            common_equations(a.replace("= ltb (number", "= leb (number"), l)

    def test_evidence(self):
        folder = ROOT / "evidence/contracts"
        manifest = json.loads((folder / "contracts.json").read_text())
        names = [b["name"] for b in manifest["contracts"]]
        self.assertEqual(len(set(names)), 14)
        for key, path, n in [
            ("extraction", "Extraction.antt", 14),
            ("antt", "src/Lib.antt", 29),
        ]:
            report = json.loads((folder / (key + ".json")).read_text())
            self.assertEqual(
                hashlib.sha256((folder / path).read_bytes()).hexdigest(),
                report["sha256"],
            )
            audit = (folder / (key + ".audit")).read_text()
            self.assertTrue(audit.endswith("passed\n"))
            self.assertEqual(audit.count("axioms: none"), n)
            self.assertEqual(len(set(report["statements"])), n)
            for theorem in report["statements"]:
                self.assertIn('of the statement of "' + theorem + '":', audit)
        from r2r.proof import audit as audit_lean

        lean = json.loads((folder / "lean.json").read_text())
        for arch in ["rv32im", "rv32imc"]:
            self.assertEqual(
                hashlib.sha256((folder / (arch + ".lean")).read_bytes()).hexdigest(),
                lean[arch]["sha256"],
            )
            log = (folder / (arch + ".audit")).read_text()
            self.assertNotIn("sorryAx", log)
            for name in names:
                tag = f"Cert_{name}_{arch}"
                audit_lean(
                    log,
                    [
                        f"Archive_{tag}.{tag}." + goal
                        for goal in [
                            "modelDomain",
                            "modelRelation",
                            "portableCorrect",
                            "modelCorrect",
                        ]
                    ],
                )
        controls = json.loads((folder / "controls.json").read_text())
        self.assertEqual(
            {c["name"] for c in controls}, {"alike", "checks", "is_at_most"}
        )

    @unittest.skipUnless((REPO / ".git").exists(), "needs the pinned Rattle checkout")
    def test_cohort(self):
        items = suite()
        self.assertEqual(len(items), 14)
        self.assertEqual(sum(len(b.raw("requires")) for b, m in items), 3)
        self.assertEqual(sum("targets" in str(m["attributes"]) for b, m in items), 5)
        for k, n in [("partial", 5), ("total", 7), ("noPanic", 2)]:
            self.assertEqual(sum(b.contract.mode == k for b, m in items), n)
        from r2r.contract_study import emit
        from tempfile import TemporaryDirectory
        from pathlib import Path

        with TemporaryDirectory() as t:
            emit(Path(t), items)
            archived = ROOT / "evidence/contracts"
            for f in Path(t).rglob("*"):
                if f.is_file():
                    self.assertEqual(
                        f.read_bytes(),
                        (archived / f.relative_to(t)).read_bytes(),
                        str(f),
                    )


if __name__ == "__main__":
    unittest.main()
