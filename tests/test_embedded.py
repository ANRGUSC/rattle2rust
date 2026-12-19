import json, unittest
from embedded.fields import fields, items, HERE, source
from r2r.front import parse
from r2r.semantics import validate


class Embedded(unittest.TestCase):
    def test_layouts(self):
        rows = list(fields())
        self.assertEqual(len(rows), 100)
        self.assertEqual(len({(lo, size) for _, lo, size in rows}), 100)
        self.assertEqual(
            (HERE / "fields.rt").read_text(), "\n".join(source(*r) for r in rows)
        )
        results = json.loads((HERE / "runs.json").read_text())
        self.assertEqual(
            {(r["name"], r["arch"]) for r in results},
            {(n, a) for n, _, _ in rows for a in ["rv32im", "rv32imc"]},
        )
        self.assertTrue(all(r["unicorn"] == r["qemu"] == 128 for r in results))
        for f, _, lo, size in items():
            validate(f)

    def test_mutants(self):
        text = source("field", 8, 256)
        for bad in [
            text.replace(">> 8", ">> 7"),
            text.replace("% 256", "% 255"),
            text.replace("/ 256", "/ 0"),
            text.replace("& 255", "& 127"),
        ]:
            with self.assertRaises(ValueError):
                validate(parse(bad)[0])

    def test_certificates(self):
        import hashlib, zipfile
        from r2r.proof import audit
        from frontends.rattle.compiler import obligations, rows
        from frontends.rattle.projections import elaborate

        pairs = [(b, None) for _, b, _, _ in items()]
        summary = json.loads((HERE / "elaboration.json").read_text())
        self.assertEqual(summary["statements"], list(obligations(pairs)))
        self.assertEqual(summary["axioms"], [])
        with zipfile.ZipFile(HERE / "certificates.zip") as z:
            self.assertIsNone(z.testzip())
            self.assertEqual(rows(pairs), z.read("headers.tsv").decode())
            self.assertEqual(elaborate(pairs), z.read("Elaborated.antt").decode())
            log = z.read("elaboration.audit").decode()
            self.assertEqual(log.count("axioms: none"), 600)
            for statement in summary["statements"]:
                self.assertIn('of the statement of "' + statement + '":', log)
            for arch in ("rv32im", "rv32imc"):
                entries = [
                    r
                    for r in json.loads((HERE / "runs.json").read_text())
                    if r["arch"] == arch
                ]
                for i in range(0, 100, 20):
                    batch = f"Fields_{arch}_{i}"
                    module = z.read(batch + ".lean").decode()
                    dep = z.read(batch + ".audit").decode()
                    self.assertNotIn("sorryAx", dep)
                    for r in entries[i : i + 20]:
                        key = r["name"] + "_" + arch
                        self.assertEqual(
                            hashlib.sha256(z.read(key + ".elf")).hexdigest(), r["elf"]
                        )
                        self.assertIn(r["elf"], module)
                        audit(
                            dep,
                            [
                                "Cert_" + key + "." + g
                                for g in (
                                    "correspondence",
                                    "scalar_correct",
                                    "agreement",
                                    "application",
                                    "satisfies",
                                )
                            ],
                        )

    def test_streams(self):
        import hashlib, zipfile
        from r2r.proof import audit

        rows = json.loads((HERE / "apps.json").read_text())
        self.assertEqual(len(rows), 10)
        self.assertEqual(sum(r["events"] for r in rows), 41598)
        self.assertEqual(len({r["trace_sha256"] for r in rows}), 5)
        with zipfile.ZipFile(HERE / "applications.zip") as z:
            self.assertIsNone(z.testzip())
            checks = json.loads(z.read("checks.json"))
            self.assertEqual(checks, json.loads((HERE / "checks.json").read_text()))
            self.assertEqual(len(checks), 10)
            self.assertTrue(
                all(
                    r["counterexample"] == "unsat" and r["mutant"] == "sat"
                    for r in checks
                )
            )
            for r in rows:
                name, arch = r["app"], r["arch"]
                self.assertEqual(
                    hashlib.sha256(z.read(f"{arch}/{name}/{name}.elf")).hexdigest(),
                    r["elf_sha256"],
                )
                audit(
                    z.read("Transitions.audit").decode(),
                    [f"App_{name}_{arch}.correspondence"],
                )
                validate(parse((HERE / "apps" / (name + ".rt")).read_text())[0])
