"""Render genuine compiler MIR as version 2 Lean programs (MirV2.lean).

Input is the decoded bodies export of one source module plus the bodies of
upstream core's scalar functions, both stored under snapshots/ and rebuilt by
CI. This adapter and the wire decoder stay trusted; anything outside the
fragment is rejected with its exact cause. No source text is consulted.
"""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SNAPSHOTS = HERE / "snapshots"
ENTRY = "rattle_preview::"
COMPARE = {"Eq": "eq", "Ne": "ne", "Lt": "lt", "Le": "le", "Gt": "gt", "Ge": "ge"}
LOGIC = {"BitAnd": "band", "BitOr": "bor", "BitXor": "bxor"}


class Rejected(ValueError):
    """Outside the supported fragment; the message is the reported cause."""


def need(ok, cause):
    if not ok:
        raise Rejected(cause)


def ty(node):
    if node["kind"] == "Bool":
        return "flag"
    if node["kind"] == "Int":
        name = node["args"][0]["kind"]
        return f"(.int {str(name[0] == 'I').lower()} {int(name[1:])})"
    raise Rejected(f"type {node['kind']}")


def width(node):
    return int(node["args"][0]["kind"][1:]) if node["kind"] == "Int" else 1


def lean_ty(t):
    return ".flag" if t == "flag" else t


class Function:
    def __init__(self, fn, number):
        self.fn, self.number = fn, number
        need(fn["has_body"] and fn["entry"]["kind"] == "Start", "resumable entry")
        # A closed function may list type terms; using one below is rejected by `ty`.
        need(fn["generics"]["parameter_count"] == 0, "generic function")
        self.types = fn["parameters"] + fn["variables"]

    def local(self, i):
        need(0 <= i < len(self.types), "invalid local")
        return self.types[i]

    def operand(self, node):
        """(type node, Lean operand)"""
        kind, args = node["kind"], node["args"]
        if kind == "Copy":
            t = self.local(args[0])
            return t, f"(.copy (t := {lean_ty(ty(t))}) {args[0]})"
        t, bits = args
        need(0 <= bits < 2 ** width(t), "constant out of range")
        if ty(t) == "flag":
            return t, f"(.const (t := .flag) {str(bool(bits)).lower()})"
        return t, f"(.const (t := {ty(t)}) {bits}#{width(t)})"

    def typed(self, node, t, what="operand type mismatch"):
        actual, text = self.operand(node)
        need(actual == t, what)
        return text

    def rvalue(self, node):
        """(result type node, Lean rvalue)"""
        kind, args = node["kind"], node["args"]
        boolean = {"kind": "Bool", "args": []}
        if kind == "Operand":
            t, a = self.operand(args[0])
            ty(t)
            return t, f"(.use {a})"
        if kind == "Unary":
            op, t, x = args
            a = self.typed(x, t)
            if op["kind"] == "Not":
                return t, f"(.{'notFlag' if ty(t) == 'flag' else 'not'} {a})"
            raise Rejected(f"unary {op['kind']}")
        if kind in ("Cast", "TruncatingCast"):
            t, to, x = args
            a = self.typed(x, t)
            need(ty(to) != "flag", "cast to bool")
            if ty(t) == "flag":
                return to, f"(.castFlag {a})"
            return to, f"(.cast .{'exact' if kind == 'Cast' else 'truncating'} {a})"
        need(kind == "Binary", f"rvalue {kind}")
        op, t, x, y = args
        name, mode = op["kind"], (op["args"][0]["kind"].lower() if op["args"] else None)
        a = self.typed(x, t)
        if name in ("Shl", "Shr", "RotateLeft", "RotateRight"):
            amount, b = self.operand(y)
            need(ty(t) != "flag" and ty(amount) != "flag", f"{name} on bool")
            need(mode in (None, "strict", "wrapping"), f"{name} {mode}")
            lean = {"Shl": "shl", "Shr": "shr", "RotateLeft": "rotl", "RotateRight": "rotr"}[name]
            return t, f"(.shift .{lean} {str(mode == 'strict').lower()} {a} {b})"
        b = self.typed(y, t)
        if name in COMPARE:
            return boolean, f"(.{'cmpFlag' if ty(t) == 'flag' else 'cmp'} .{COMPARE[name]} {a} {b})"
        if name in LOGIC:
            return t, f"(.{'bool' if ty(t) == 'flag' else 'bin'} .{LOGIC[name]} {a} {b})"
        need(ty(t) != "flag", f"{name} on bool")
        if name in ("Add", "Sub", "Mul", "Div", "Rem"):
            need(mode in ("strict", "wrapping", "saturating"), f"{name} {mode}")
            return t, f"(.bin (.{name.lower()} .{mode}) {a} {b})"
        if name in ("Min", "Max") and mode == "strict":
            return t, f"(.bin .{name.lower()} {a} {b})"
        raise Rejected(f"binary {name}")

    def body(self, statements):
        parts = [self.statement(s) for s in statements]
        text = ".skip"
        for part in reversed(parts):
            text = part if text == ".skip" else f"(.seq {part} {text})"
        return text

    def statement(self, s):
        kind, args = s["kind"], s["args"]
        if kind == "Assign":
            t, e = self.rvalue(args[1])
            need(self.local(args[0]) == t, "assignment type mismatch")
            return f"(.assign (t := {lean_ty(ty(t))}) {args[0]} {e})"
        if kind == "Call":
            dst, ref, operands = args
            need(ref["kind"] == "Function" and not ref["args"][1], f"call through {ref['kind']} or with generics")
            t = self.local(dst)
            listed = ", ".join(f"⟨{lean_ty(ty(o))}, {a}⟩" for o, a in map(self.operand, operands))
            return f"(.call (t := {lean_ty(ty(t))}) {dst} {self.number[ref['args'][0]]} [{listed}])"
        if kind == "Cond":
            p = self.typed(args[0], {"kind": "Bool", "args": []})
            return f"(.cond {p} {self.body(args[1])} {self.body(args[2])})"
        if kind == "Switch":
            t, x = self.operand(args[0])
            need(ty(t) != "flag", "switch on bool")
            arms = ", ".join(f"({a['keys']}, {self.body(a['body'])})" for a in args[1])
            return f"(.switch {x} [{arms}] {self.body(args[2])})"
        if kind == "Block":
            return f"(.block {self.body(args[0])})"
        if kind == "Exit":
            return f"(.exit {args[0]})"
        if kind == "Return":
            return f"(.ret {self.typed(args[0], self.fn['result'], 'return type mismatch')})"
        raise Rejected(f"statement {kind}")

    def render(self):
        params = ", ".join(lean_ty(ty(t)) for t in self.fn["parameters"])
        return f"⟨[{params}], {lean_ty(ty(self.fn['result']))},\n    {self.body(self.fn['body'])}⟩"


def callees(node):
    if isinstance(node, list):
        for x in node:
            yield from callees(x)
    elif isinstance(node, dict):
        if node.get("kind") == "Call":
            ref = node["args"][1]
            need(ref["kind"] == "Function" and not ref["args"][1], f"call through {ref['kind']} or with generics")
            yield ref["args"][0]
        else:
            for x in node.values():
                yield from callees(x)


def closure(entry, table):
    """Entry first, every function before its callees; recursion is rejected."""
    order, state = [], {}

    def visit(fn):
        state[fn["id"]] = "open"
        for callee in callees(fn["body"]):
            need(callee in table, f"callee {callee} has no available body")
            need(state.get(callee) != "open", "recursion")
            if callee not in state:
                visit(table[callee])
        state[fn["id"]] = "done"
        order.append(fn)

    visit(entry)
    return order[::-1]


class Corpus:
    def __init__(self, snapshots=SNAPSHOTS):
        self.snapshots = snapshots
        self.modules = {}
        library = json.loads((snapshots / "core-scalars.json").read_text())
        self.library = {f["id"]: f for f in library["functions"]}

    def module(self, name):
        if name not in self.modules:
            from rattlec.mir_codec import decode
            data = bytes.fromhex((self.snapshots / (name + ".rtb.hex")).read_text())
            self.modules[name] = hashlib.sha256(data).hexdigest(), decode(data)["functions"]
        return self.modules[name]

    def program(self, source, symbol):
        """(record, Lean `List Fn`) for one named function, or Rejected."""
        stem = Path(source).stem
        name = "buffers-remaining" if stem == "buffers" else stem
        digest, functions = self.module(name)
        found = [f for f in functions if f["name"] == ENTRY + symbol and f["has_body"]]
        need(found or (stem, symbol) != ("buffers", "app_free"),
             "the compiler rejects this declaration, so it has no MIR")
        need(found, "no body with this name in the compiler's MIR")
        need(len(found) == 1, "ambiguous body")
        entry, = found
        order = closure(entry, {**self.library, **{f["id"]: f for f in functions if f["has_body"]}})
        number = {f["id"]: len(order) - 1 - i for i, f in enumerate(order)}
        u32 = {"kind": "Int", "args": [{"kind": "U32", "args": []}]}
        need(all(t == u32 for t in entry["parameters"] + [entry["result"]]), "entry is not u32 to u32")
        need(len(entry["parameters"]) <= 8, "arguments on the stack")
        text = "[" + ",\n  ".join(Function(f, number).render() for f in order) + "]"
        record = {"module": name, "artifact_sha256": digest, "parameters": len(entry["parameters"]),
                  "functions": [{"id": f["id"], "name": f["name"]} for f in order],
                  "bodies_sha256": hashlib.sha256(json.dumps([f["body"] for f in order], sort_keys=True).encode()).hexdigest()}
        return record, text
