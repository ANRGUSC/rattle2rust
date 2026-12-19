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
