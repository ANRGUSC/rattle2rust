"""Rust emission from real decoded unsigned scalar MIR, not source-text erasure.

The resulting ELF is independently translation-validated by Lean. This
restricted emitter preserves the original MIR's local numbers and assignment
order, and rejects unsupported statements and arithmetic modes.
"""
from __future__ import annotations

from extract import Adapter, enum, require, tagged, Rejected


class RustEmitter:
    def __init__(self, function):
        self.adapter = Adapter(function)
        require(self.adapter.width == 32, "Rust target bridge requires u32")
        self.used = set()

    def local(self, index):
        self.adapter.local(index)
        self.used.add(index)
        return f"v{index}"

    def operand(self, node):
        sort, _ = self.adapter.operand(node)
        if node["kind"] == "Copy":
            return self.local(node["args"][0])
        _, n = node["args"]
        if sort == "flag":
            return "true" if n else "false"
        return f"{n}u32"

    def value(self, node):
        self.adapter.rvalue(node)
        if node["kind"] == "Operand":
            return self.operand(node["args"][0])
        op, _, left, right = tagged(node, "Binary", 4)
        a, b = self.operand(left), self.operand(right)
        kind = op["kind"]
        if kind in ("Add", "Sub", "Mul"):
            mode, = tagged(op, kind, 1)
            require(enum(mode, "Wrapping"), "strict arithmetic not supported by total backend")
            return f"{a}.wrapping_{kind.lower()}({b})"
        symbols = {"BitAnd": "&", "BitOr": "|", "BitXor": "^",
                   "Eq": "==", "Ne": "!=", "Lt": "<", "Le": "<=", "Gt": ">", "Ge": ">="}
        if kind in symbols:
            return f"({a} {symbols[kind]} {b})"
        raise Rejected(f"unsupported Rust emitter op {kind}")

    def statements(self, statements, indent=1):
        lines = []
        tab = "    " * indent
        for stmt in statements:
            kind = stmt["kind"]
            if kind == "Assign":
                dst, e = tagged(stmt, "Assign", 2)
                lines.append(f"{tab}{self.local(dst)} = {self.value(e)};")
            elif kind == "Return":
                value, = tagged(stmt, "Return", 1)
                lines.append(f"{tab}return {self.operand(value)};")
            elif kind == "Cond":
                pred, yes, no = tagged(stmt, "Cond", 3)
                lines.append(f"{tab}if {self.operand(pred)} {{")
                lines += self.statements(yes, indent + 1)
                lines.append(f"{tab}}} else {{")
                lines += self.statements(no, indent + 1)
                lines.append(f"{tab}}}")
            else:
                raise Rejected(f"unsupported Rust emitter statement {kind}")
        return lines

    def emit(self, function, symbol):
        # The independent adapter's typed validation must succeed before we
        # emit anything; direct calls, invalid types, and fallthrough reject.
        self.adapter.generate(function)
        lines = self.statements(function["body"])
        params = ", ".join(f"mut v{n}: u32" for n in range(self.adapter.params))
        decl = []
        for n in sorted(self.used):
            if n >= self.adapter.params:
                ty = "u32" if self.adapter.local(n) == "word" else "bool"
                # No default value: Rust's definite-assignment analysis is
                # required, rather than silently assigning zero to locals.
                decl.append(f"    let mut v{n}: {ty};")
        return "\n".join([
            "#![no_std]",
            "#![allow(unused_mut, unused_parens)]",
            "#[no_mangle]",
            f'pub extern "C" fn {symbol}({params}) -> u32 {{',
            *decl, *lines, "}", "",
        ])


def rust_from_mir(function, symbol):
    return RustEmitter(function).emit(function, symbol)
