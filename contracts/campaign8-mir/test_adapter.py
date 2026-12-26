"""Controls: the adapter rejects what version 2 does not model, by cause."""
import json
import unittest

from adapter import Corpus, Function, Rejected, closure

ROSTER = json.loads((__import__("pathlib").Path(__file__).resolve().parents[1]
                     / "campaign6-evaluation/roster.json").read_text())["programs"]
U32 = {"kind": "Int", "args": [{"kind": "U32", "args": []}]}
BOOL = {"kind": "Bool", "args": []}


def node(kind, *args):
    return {"kind": kind, "args": list(args)}


def function(body, ident="a"):
    return {"id": ident, "name": ident, "has_body": True, "generics": {"parameter_count": 0, "terms": []},
            "parameters": [U32], "result": U32, "variables": [U32, BOOL], "entry": node("Start"), "body": body}


def binary(op, *operands):
    return node("Assign", 1, node("Binary", op, U32, *operands))


COPY, FLAG = node("Copy", 0), node("Copy", 2)


class Controls(unittest.TestCase):
    def rejected(self, statement, cause):
        with self.assertRaisesRegex(Rejected, cause):
            Function(function([statement]), {}).render()

    def test_development(self):
        corpus, causes = Corpus(), {}
        for p in ROSTER:
            if p["split"] == "development":
                try:
                    corpus.program(p["source"], p["symbol"])
                except Rejected as err:
                    causes[p["id"]] = str(err)
        self.assertEqual(list(causes), ["free"])
        self.assertIn("no MIR", causes["free"])

    def test_unmodelled(self):
        self.rejected(node("Loop", []), "statement Loop")
        self.rejected(node("Abort", node("UserAbort")), "statement Abort")
        self.rejected(binary(node("BitNand"), COPY, COPY), "binary BitNand")
        self.rejected(binary(node("Shl", node("Saturating")), COPY, COPY), "Shl saturating")
        self.rejected(binary(node("Add", node("AnyNan")), COPY, COPY), "Add anynan")
        self.rejected(node("Assign", 1, node("Load", {})), "rvalue Load")

    def test_types(self):
        self.rejected(binary(node("BitAnd"), COPY, FLAG), "operand type mismatch")
        self.rejected(node("Assign", 2, node("Operand", COPY)), "assignment type mismatch")
        self.rejected(node("Return", FLAG), "return type mismatch")
        self.rejected(node("Return", node("Constant", U32, 2**32)), "constant out of range")

    def test_calls(self):
        call = lambda to: node("Call", 1, node("Function", to, []), [COPY])
        a = function([call("a")])
        with self.assertRaisesRegex(Rejected, "recursion"):
            closure(a, {"a": a})
        with self.assertRaisesRegex(Rejected, "no available body"):
            closure(function([call("b")]), {})
        with self.assertRaisesRegex(Rejected, "generics"):
            closure(function([node("Call", 1, node("Indirect", COPY), [])]), {})


if __name__ == "__main__":
    unittest.main()
