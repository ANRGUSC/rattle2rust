"""Translate trusted, pinned Rattle bodies exports into typed Lean ASTs.

The Python wire decoder and this adapter remain in the TCB.  The Lean theorem
starts at the generated typed MIR, not the source or the serialized bytes.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from rattlec.mir_codec import COMPILER, decode

PIN = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
DECODER_PIN = "ef9a3c67d6da5f73517715df1ac9d60f8fe9db5c"


class Rejected(ValueError):
    """No fallback to source syntax, silent operator coercion, or skipped MIR."""


def require(condition, message):
    if not condition:
        raise Rejected(message)


def tagged(node, tag, arity):
    require(node["kind"] == tag and len(node["args"]) == arity,
            f"expected {tag}/{arity}, got {node}")
    return node["args"]


def enum(node, kind):
    return node == {"kind": kind, "args": []}


def width(ty):
    if ty["kind"] == "Int":
        int_ty, = tagged(ty, "Int", 1)
        for n in (8, 16, 32):
            if enum(int_ty, f"U{n}"):
                return n
    return None


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Adapter:
    """Scalar locals use their actual MIR index; unused non-scalar slots
    may be present because upstream retains allocation/layout temporaries."""

    def __init__(self, fn):
        require(fn["has_body"] and enum(fn["entry"], "Start"), "not a plain executable function")
        require(fn["generics"] == {"parameter_count": 0, "terms": []}, "generic entry")
        self.width = width(fn["result"])
        require(self.width is not None, "result must be a supported unsigned word")
        require(all(width(t) == self.width for t in fn["parameters"]),
                "input types must equal result width")
        self.params = len(fn["parameters"])
        self.types = fn["parameters"] + fn["variables"]

    def ty(self, ty):
        if width(ty) == self.width:
            return "word"
        if enum(ty, "Bool"):
            return "flag"
        raise Rejected(f"unsupported accessed local/operand type: {ty}")

    def local(self, index):
        require(type(index) is int and 0 <= index < len(self.types), f"invalid local {index}")
        return self.ty(self.types[index])

    def operand(self, node):
        if node["kind"] == "Copy":
            index, = tagged(node, "Copy", 1)
            return self.local(index), f"(.var {index})"
        if node["kind"] in ("Constant", "WideConstant"):
            ty, val = tagged(node, node["kind"], 2)
            sort = self.ty(ty)
            require(type(val) is int and 0 <= val < (2**self.width if sort == "word" else 2),
                    "constant out of range")
            if sort == "word":
                return sort, f"(.word (BitVec.ofNat {self.width} {val}))"
            return sort, "(.flag true)" if val else "(.flag false)"
        raise Rejected(f"unsupported Operand: {node['kind']}")

    def expect_operand(self, node, sort):
        actual, rendered = self.operand(node)
        require(actual == sort, f"operand type mismatch: expected {sort}, got {actual}")
        return rendered

    def rvalue(self, node):
        if node["kind"] == "Operand":
            operand, = tagged(node, "Operand", 1)
            return self.operand(operand)
        op, ty, left, right = tagged(node, "Binary", 4)
        require(self.ty(ty) == "word", "only unsigned word binary operands supported")
        l = self.expect_operand(left, "word")
        r = self.expect_operand(right, "word")
        kind = op["kind"]
        if kind in ("Add", "Sub", "Mul"):
            mode, = tagged(op, kind, 1)
            if enum(mode, "Strict"):
                name = kind.lower()
            elif enum(mode, "Wrapping"):
                name = "wrapping" + kind
            else:
                raise Rejected(f"unsupported arithmetic mode {mode}")
            return "word", f"(.bin .{name} {l} {r})"
        bitops = {"BitAnd": "band", "BitOr": "bor", "BitXor": "bxor"}
        if kind in bitops:
            tagged(op, kind, 0)
            return "word", f"(.bin .{bitops[kind]} {l} {r})"
        if kind in ("Eq", "Ne", "Lt", "Le", "Gt", "Ge"):
            tagged(op, kind, 0)
            return "flag", f"(.cmp .{kind.lower()} {l} {r})"
        raise Rejected(f"unsupported BinaryOp: {kind}")

    def sequence(self, body, tail=None, exits=()):
        # Flatten structured blocks, with their ordered continuation semantics.
        # This is a trusted adapter, not a proved decoder. Every encountered
        # statement must fit the subset (even statically unreachable ones).
        for stmt in reversed(body):
            kind = stmt["kind"]
            if kind == "Assign":
                index, rhs = tagged(stmt, "Assign", 2)
                sort, expression = self.rvalue(rhs)
                require(self.local(index) == sort, "assignment type mismatch")
                require(tail is not None, "assignment can fall off without return")
                tail = f"(.assign (t := .{sort}) {index} {expression} {tail})"
            elif kind == "Return":
                operand, = tagged(stmt, "Return", 1)
                tail = f"(.ret {self.expect_operand(operand, 'word')})"
            elif kind == "Cond":
                pred, yes, no = tagged(stmt, "Cond", 3)
                cond = self.expect_operand(pred, "flag")
                y = self.sequence(yes, tail, exits)
                n = self.sequence(no, tail, exits)
                require(y is not None and n is not None, "conditional may fall off without return")
                tail = f"(.branch {cond} {y} {n})"
            elif kind == "Block":
                nested, = tagged(stmt, "Block", 1)
                tail = self.sequence(nested, tail, (tail, *exits))
            elif kind == "Exit":
                depth, = tagged(stmt, "Exit", 1)
                require(type(depth) is int and 0 <= depth < len(exits), "invalid block exit")
                tail = exits[depth]
                require(tail is not None, "block exit can fall off without return")
            else:
                raise Rejected(f"unsupported Statement {kind} at byte {stmt['offset']}")
        return tail

    def structured(self, body):
        """Render the original nested statement tree independently of CPS."""
        result = ".skip"
        for stmt in reversed(body):
            kind = stmt["kind"]
            if kind == "Assign":
                index, rhs = tagged(stmt, "Assign", 2)
                sort, exp = self.rvalue(rhs)
                require(self.local(index) == sort, "assignment type mismatch")
                node = f"(.assign (t := .{sort}) {index} {exp})"
            elif kind == "Return":
                operand, = tagged(stmt, "Return", 1)
                node = f"(.ret {self.expect_operand(operand, 'word')})"
            elif kind == "Cond":
                pred, yes, no = tagged(stmt, "Cond", 3)
                cond = self.expect_operand(pred, "flag")
                node = f"(.cond {cond} {self.structured(yes)} {self.structured(no)})"
            elif kind == "Block":
                nested, = tagged(stmt, "Block", 1)
                node = f"(.block {self.structured(nested)})"
            elif kind == "Exit":
                depth, = tagged(stmt, "Exit", 1)
                require(type(depth) is int and depth >= 0, "invalid exit depth")
                node = f"(.exit {depth})"
            else:
                raise Rejected(f"unsupported Statement {kind} at byte {stmt['offset']}")
            result = f"(.seq {node} {result})"
        return result

    def generate(self, fn):
        result = self.sequence(fn["body"])
        require(result is not None, "function does not return")
        return result


def bind(source: Path, artifact: Path, function: str):
    data = artifact.read_bytes()
    report = decode(data)
    require(report["compiler"] == COMPILER, "compiler hash mismatch")
    candidates = [fn for fn in report["functions"]
                  if fn["name"] == function and fn["has_body"]]
    require(len(candidates) == 1, f"expected one named body for {function}")
    fn, = candidates
    adapter = Adapter(fn)
    code = adapter.generate(fn)
    structured = adapter.structured(fn["body"])
    manifest = {
        "format": "campaign6-mir-v1",
        "source_sha256": digest(source.read_bytes()),
        "artifact_sha256": digest(data),
        "upstream_pin": PIN,
        "compiler_version": COMPILER,
        "decoder_pin": DECODER_PIN,
        "function": function,
        "function_id": fn["id"],
        "width": adapter.width,
        "parameters": adapter.params,
        "body": fn["body"],
        "lean_code_sha256": digest(code.encode("utf8")),
        "lean_structured": structured,
        "lean_structured_sha256": digest(structured.encode("utf8")),
        "source_to_mir_proved": False,
        "wire_decoder_proved": False,
    }
    return manifest, code


def lean_module(manifest, code, suffix=""):
    w = manifest["width"]
    return f"""import Structured

namespace Campaign6.Mir.Fixture{suffix}
open Campaign6.Mir

def sourceDigest : String := "{manifest['source_sha256']}"
def bodiesDigest : String := "{manifest['artifact_sha256']}"
def functionId : String := "{manifest['function_id']}"
def body : Code {w} := {code}
def rawBody : Stmt {w} := {manifest['lean_structured']}

-- The independently rendered structured AST must agree by kernel reduction
-- with the adapter-produced CPS body.
theorem flatten_agrees : rawBody.flatten = body := by rfl

theorem structured_normalized (args : List (BitVec {w})) :
    (body.compile (fun _ n => .var n)).run (inputs args) = rawBody.run (inputs args) := by
  rw [← flatten_agrees]
  exact Stmt.normalize_correct rawBody (inputs args)

#print axioms structured_normalized

theorem normalized (args : List (BitVec {w})) :
    (body.compile (fun _ n => .var n)).run (inputs args) = body.run (inputs args) :=
  compile_inputs_correct body (inputs args)

#print axioms normalized
end Campaign6.Mir.Fixture{suffix}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("function")
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    manifest, code = bind(args.source, args.artifact, args.function)
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (args.out / "Fixture.lean").write_text(lean_module(manifest, code))


if __name__ == "__main__":
    main()
