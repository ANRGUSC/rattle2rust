from .front import *
from .semantics import validate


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
