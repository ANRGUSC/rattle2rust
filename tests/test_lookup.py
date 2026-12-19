import unittest
from r2r.front import parse
from r2r.rust import packed_lookup
from r2r.semantics import run


class Switch(unittest.TestCase):
    def test_lookup(self):
        for arms in [
            "0 => 0, 1 => 1, 2 => 5, _ => 9",
            "3 => 8, 3 => 5, 2 => 4, 0 => 9, _ => 7",
        ]:
            body = parse("fn f(x:u32)->u32 { match x & 3 { " + arms + " } }")[0].body
            key, data, width = packed_lookup(body)
            for x in range(16):
                self.assertEqual(
                    run(body, dict(x=x)), data >> (run(key, dict(x=x)) * width) & 255
                )

    def test_fallback(self):
        for choice in [
            "match x {0 => 2, _ => 4}",
            "match x & 1 {0 => x, _ => 7}",
            "match x & 3 {0 => 256, 1 => 1, 2 => 5, _ => 9}",
        ]:
            self.assertIsNone(
                packed_lookup(parse("fn f(x:u32)->u32 {" + choice + "}")[0].body)
            )
