from dataclasses import replace
import unittest, tempfile, json
from pathlib import Path
from r2r.front import parse
from r2r.model import candidate, Model, request, diagnostic
from r2r.rust import rust
from r2r.build import build, vectors, emulate
from r2r.semantics import validate, run
from r2r.proof import audit, ROOT


class Pipeline(unittest.TestCase):
    def test_guards(self):
        for body in (
            "x+1",
            "x-1",
            "x*x",
            "1/x",
            "x%0",
            "x<<x",
            "let unused=x+1; 0",
            "[x,1][2]",
            "x as u8",
            "unsafe {x}",
            "x.foo()",
            "let a=x; a=2; a",
            "let x=1; x",
            "x;",
            "0 } garbage { 1",
            "let a=0; while a<1 { a+=1; } a",
        ):
            with self.subTest(body=body), self.assertRaises(ValueError):
                rust(parse("fn f(x:u32) -> u32 {" + body + "}"))

    def test_contract_refusal(self):
        for c in (
            "requires { x < 0 }",
            "requires { x < 2 } requires { x > 5 }",
            "ensures { result ≡ x + 1 }",
            "ensures { something x }",
            "requires { x ≡ result }",
        ):
            with self.subTest(c=c), self.assertRaises(ValueError):
                rust(parse("fn f(x:u32)->u32 " + c + " {x}"))

    def test_bool_contracts(self):
        f = parse(
            "fn f(x:bool,y:bool)->bool requires {x ≡ true} ensures {result ≡ y} { y }"
        )[0]
        rust([f])
        self.assertEqual({x for (x, y), v in vectors(f)}, {True})
        with self.assertRaises(ValueError):
            rust(parse("fn f(x:bool)->bool ensures {result ≡ x} { !x }"))
        with self.assertRaises(ValueError):
            rust(
                parse(
                    "fn f(x:bool)->u32 ensures {(result ≡ cond x 4 0) × (result ≤ 3)} {if x {4} else {0}}"
                )
            )
        rust(
            parse("fn dec(x:u32)->u32 ensures {result ≡ x - 8} { x.saturating_sub(8) }")
        )

    def test_path(self):
        f = parse("fn dec(x:u32)->u32 { if x == 0 {0} else {x-1} }")[0]
        validate(f)
        self.assertEqual(run(f.body, {"x": 0}), 0)

    def test_calls(self):
        fs = parse(
            "fn plus(x:u32)->u32{x.wrapping_add(1)} fn twice(x:u32)->u32{plus(plus(x))}"
        )
        rust(fs)
        self.assertEqual(run(fs[-1].body, {"x": 4294967295}), 1)

    def test_short_circuit(self):
        f = parse("fn ok(x:u32)->bool{x != 0 && 19 / x < 2}")[0]
        validate(f)
        self.assertFalse(run(f.body, {"x": 0}))

    def test_match(self):
        f = parse((ROOT / "examples/packet.rt").read_text())[0]
        self.assertEqual(
            [run(f.body, {"header": x << 8}) for x in range(4)], [0, 128, 0, 256]
        )

    def test_filter(self):
        f = parse((ROOT / "examples/fir.rt").read_text())[0]
        self.assertEqual(run(f.body, dict(a=2, b=3, c=4)), 31)

    def test_model(self):
        f = parse((ROOT / "examples/midpoint.rt").read_text())[0]
        validate(f, candidate(f, "(x & y).wrapping_add((x ^ y) >> 1)").body)
        for c in ("x", "0", "x+y", "unsafe { x }", "x; y", "x //"):
            with self.subTest(c=c), self.assertRaises(ValueError):
                validate(f, candidate(f, c).body)

    def test_audit(self):
        with self.assertRaises(ValueError):
            audit("'X' depends on axioms: [sorryAx]", ["X"])
        with self.assertRaises(ValueError):
            audit("", ["X"])

    def test_rustc_feedback(self):
        self.assertEqual(
            diagnostic(
                ValueError(
                    json.dumps(
                        dict(level="error", message="bad type", code=dict(code="E0308"))
                    )
                )
            ),
            "E0308 bad type",
        )

    def test_binary_mutation(self):
        f = parse((ROOT / "examples/max.rt").read_text())[0]
        with tempfile.TemporaryDirectory() as d:
            for target in ("rv32im", "rv32imc"):
                elf = build([f], Path(d), target)[f.name]
                self.assertEqual(emulate(elf, vectors(f)), 64)
                wrong = build(
                    [replace(candidate(f, "if a < b { a } else { b }"), clauses=[])],
                    Path(d),
                    target,
                )[f.name]
                with self.assertRaises(ValueError):
                    emulate(wrong, vectors(f))

    def test_promotion(self):
        f = parse((ROOT / "examples/midpoint.rt").read_text())[0]
        self.assertIn(".midpoint(", rust([f]))
        with self.assertRaises(ValueError):
            rust([f], allow_proposal=False)

    def test_source_rules(self):
        from r2r.corpus import programs

        for _, s in list(programs())[:16]:
            rust(parse(s))

    def test_counted_loop(self):
        f = parse((ROOT / "examples/window.rt").read_text())[0]
        self.assertEqual(run(f.body, dict(a=4294967295, b=3, c=2)), 4)
        for step in ("i+=2;", "i+=1; i+=1;", "i-=1;", ""):
            with self.assertRaises(ValueError):
                parse("fn f(x:u32)->u32 {let mut i=0; while i<3 {" + step + "} i}")

    def test_median(self):
        f = parse((ROOT / "examples/median.rt").read_text())[-1]
        import itertools

        for row in itertools.product([0, 1, 2, 4294967295], repeat=3):
            self.assertEqual(run(f.body, dict(zip(f.args, row))), sorted(row)[1])
