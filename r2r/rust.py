from .front import *
from .semantics import validate


def packed_lookup(tree):
    """Compile a small exhaustive masked switch into one immediate.

    LLVM can otherwise introduce a data section unavailable in leaf images.
    Fall back for nonconstant arms, noncontiguous masks and partial tables.
    """
    if tree.op != "if" or tree.ty != U:
        return None
    test = tree.args[0]
    if test.op != "==" or test.args[0].op != "&":
        return None
    key = test.args[0]
    bound = key.args[1]
    if bound.op != "num":
        return None
    count = bound.args[0] + 1
    if count not in (2, 4, 8, 16, 32):
        return None
    bits = 32 // count
    entries = {}
    while tree.op == "if":
        cond, value, tree = tree.args
        if (
            cond.op != "=="
            or cond.args[0] != key
            or cond.args[1].op != "num"
            or value.op != "num"
        ):
            return None
        entries.setdefault(cond.args[1].args[0], value.args[0])
    if tree.op != "num" or len(entries) < count - 1:
        return None
    values = [entries.get(i, tree.args[0]) for i in range(count)]
    if max(values) >= 1 << bits:
        return None
    packed = sum(v << (i * bits) for i, v in enumerate(values))
    return key, packed, bits


def emit(e, allow_proposal=False):
    o = e.op
    if o == "var":
        return "v_" + e.args[0]
    if o == "num":
        return str(e.args[0]) + "u32"
    if o == "bool":
        return str(e.args[0]).lower()
    if o == "seq":
        return emit(e.args[-1], allow_proposal)
    if table := packed_lookup(e):
        key, data, width = table
        index = emit(key, allow_proposal)
        return f"(({data}u32 >> ({index} * {width}u32)) & {(1<<width)-1}u32)"
    a, *rest = [emit(x, allow_proposal) for x in e.args]
    if o == "!":
        return f"(!{a})"
    b = rest[0]
    if o == "if":
        return f"(if {a} {{ {b} }} else {{ {rest[1]} }})"
    if o == "midpoint" and not allow_proposal:
        raise ValueError("requires rule: midpoint")
    if o == "abs_diff":
        return f"(if {a} < {b} {{ ({b}).wrapping_sub({a}) }} else {{ ({a}).wrapping_sub({b}) }})"
    if o in ("/", "%"):
        return f"(if {b} == 0 {{ 0u32 }} else {{ {a} {o} {b} }})"
    if o in methods:
        return f"({a}).{o}({b})"
    # Z3 checks ordinary arithmetic before we can elide panic paths.
    if o in ("+", "-", "*"):
        m = {"+": "add", "-": "sub", "*": "mul"}[o]
        return f"({a}).wrapping_{m}({b})"
    return f"({a} {o} {b})"


def rust(fs, allow_proposal=True):
    out = ["#![no_std]", "#![allow(unused_parens,unused_variables,non_snake_case)]"]
    for f in fs:
        validate(f)
        for k, label, c in f.clauses:
            out.append(f"// {k} {label} {{ {c} }}")
        params = ", ".join(f"v_{n}: {t}" for n, t in f.args.items())
        out.extend(
            [
                "#[no_mangle]",
                f'pub extern "C" fn r2r_{f.name}({params}) -> {f.ret} {{',
                f"    {emit(f.body,allow_proposal)}",
                "}",
            ]
        )
    return "\n".join(out) + "\n"
