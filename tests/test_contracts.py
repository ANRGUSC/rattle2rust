"""Fast fail-closed tests. The full CLI separately runs both proof assistants."""

import unittest
import json
import hashlib
from dataclasses import replace
from contracts.core import B, N, P, Contract, Term, node, ref, literal
from contracts.core.equations import common_equations, unary_equations, recurrence_laws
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

    def test_unary_interpreters(self):
        a = ANTT.with_name("Primitives.antt").read_text()
        l = LEAN.read_text()
        self.assertEqual(len(unary_equations(a, l)), 21)
        with self.assertRaises(ValueError):
            unary_equations(a.replace("U.◌/◌", "U.◌%◌"), l)
        with self.assertRaises(ValueError):
            unary_equations(
                a, l.replace("m.chooseN (m.bit (bs i))", "m.chooseN (m.bit true)")
            )
        with self.assertRaises(ValueError):
            unary_equations(a.replace("uLe (uNumber", "uLt (uNumber"), l)

    def test_primitive_statements(self):
        a = ANTT.with_name("Primitives.antt").read_text()
        l = LEAN.with_name("Primitives.lean").read_text()
        self.assertEqual(len(recurrence_laws(a, l)), 6)
        with self.assertRaises(ValueError):
            recurrence_laws(a, l.replace("rem x 0 = x", "rem x 0 = 0"))
        with self.assertRaises(ValueError):
            recurrence_laws(a.replace("U.◌<◌ U.zero y →", "U.◌≤◌ U.zero y →"), l)
        with self.assertRaises(ValueError):
            recurrence_laws(a, l.replace("mul y (quot x y)", "mul x (quot x y)"))

    def test_evidence(self):
        folder = ROOT / "evidence/contracts"
        manifest = json.loads((folder / "contracts.json").read_text())
        names = [b["name"] for b in manifest["contracts"]]
        self.assertEqual(len(set(names)), 14)
        for key, path, n in [
            ("extraction", "Extraction.antt", 14),
            ("antt", "src/Lib.antt", 81),
            ("elaboration", "Elaborated.antt", 84),
        ]:
            report = json.loads((folder / (key + ".json")).read_text())
            self.assertEqual(
                hashlib.sha256((folder / path).read_bytes()).hexdigest(),
                report["sha256"],
            )
            audit = (folder / (key + ".audit")).read_text()
            self.assertEqual(report["axioms"], [])
            self.assertEqual(report["kernels"], ["new", "proved"])
            self.assertTrue(audit.endswith("passed\n"))
            if key == "elaboration":
                self.assertEqual(
                    hashlib.sha256((folder / "headers.tsv").read_bytes()).hexdigest(),
                    report["headers_sha256"],
                )
                self.assertEqual(
                    {c["name"] for c in report["controls"]},
                    {"alike", "checks", "lower_row", "is_at_most"},
                )
                self.assertEqual(
                    set(report["statements"]),
                    {
                        "Results." + name + "_" + suffix
                        for name in names
                        for suffix in (
                            "signature",
                            "domain_elaborated",
                            "relation_elaborated",
                            "domain_packed",
                            "relation_packed",
                            "effects",
                        )
                    },
                )
                for name in names:
                    self.assertIn(f'content hash of "Bindings.{name}":', audit)
            if key == "antt":
                for name in names:
                    for side in ["domain", "relation"]:
                        self.assertIn(
                            f"ContractStudy.{name}_{side}_unary", report["statements"]
                        )
                for key_name in (
                    "plus_ok minus_ok times_ok divide_ok rem_ok eq_ok lt_ok le_ok faithful neg_ok "
                    "same_ok both_ok chooseN_ok chooseB_ok addition subtraction multiplication zero_divisor "
                    "euclidean comparisons number_transport flag_transport native_transport native_complete"
                ).split():
                    self.assertIn("ContractStudy." + key_name, report["statements"])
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
                            "unaryDomain",
                            "unaryRelation",
                            "unaryCorrect",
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
            from frontends.rattle.compiler import driver

            replay = json.loads((archived / "elaboration.json").read_text())
            self.assertEqual(
                hashlib.sha256(driver().encode()).hexdigest(), replay["driver_sha256"]
            )
            for f in Path(t).rglob("*"):
                if f.is_file():
                    self.assertEqual(
                        f.read_bytes(),
                        (archived / f.relative_to(t)).read_bytes(),
                        str(f),
                    )


if __name__ == "__main__":
    unittest.main()
