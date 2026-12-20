"""Read the compatible Rust/Rattle subset. Reject unhandled syntax."""

import json, hashlib, struct, sys, re
from pathlib import Path
from tree_sitter import Parser, Language
import tree_sitter_rust as rust

ROOT = Path(__file__).resolve().parents[1]
parser = Parser(Language(rust.language()))


def text(n):
    return n.text.decode()


def field(n, key):
    return n.child_by_field_name(key)


def seq(xs):
    result = "skip"
    for a in reversed(xs):
        result = {"seq": {"p": a, "q": result}}
    return result


def val(n):
    return {"val": {"n": n}}


def binop(op, a, b):
    return {"bin": {"op": op, "a": a, "b": b}}


def branch(n, render):
    parts = n.named_children
    return {
        "test": expr(parts[0]),
        "yes": render(parts[1]),
        "no": render(parts[2].named_children[0]) if len(parts) == 3 else "skip",
    }


def expr(n):
    t = n.type
    cs = n.named_children
    if t == "integer_literal":
        v = int(re.sub("(usize|u32)$", "", text(n).replace("_", "")), 0)
        if v > 4294967295:
            raise ValueError(text(n))
        return val(v)
    if t == "boolean_literal":
        return val(int(text(n) == "true"))
    if t == "identifier":
        return {"localVar": {"k": env[text(n)]}}
    if t == "block" and len(cs) == 1 or t == "parenthesized_expression":
        return expr(cs[0])
    if t == "type_cast_expression" and text(cs[1]) in ("usize", "u32"):
        return expr(cs[0])
    if t == "binary_expression":
        return binop(text(n.children[1]), expr(cs[0]), expr(cs[1]))
    if t == "index_expression" and text(cs[0]) == "s":
        return {"load": {"idx": expr(cs[1])}}
    if t == "if_expression" and len(cs) == 3:
        return {"choose": branch(n, expr)}
    if t == "call_expression":
        f, args = cs
        if text(f) == "io" and len(args.named_children) == 3:
            return {
                "device": dict(zip(("op", "a", "b"), map(expr, args.named_children)))
            }
        if f.type == "field_expression" and len(args.named_children) == 1:
            return binop(
                text(f.named_children[-1]),
                expr(f.named_children[0]),
                expr(args.named_children[0]),
            )
    raise ValueError(text(n))


def bind(k, x):
    global slots
    env[k] = slots
    slots += 1
    return {"assign": {"k": env[k], "rhs": x}}


def cmd(n):
    global env
    cs = n.named_children
    t = n.type
    if t == "block":
        saved = env.copy()
        p = seq([cmd(x) for x in cs if x.type != "line_comment"])
        env = saved
        return p
    if t == "expression_statement":
        return cmd(cs[0])
    if t == "if_expression":
        return {"cond": branch(n, cmd)}
    if t in ("loop_expression", "while_expression"):
        return {
            "cycle": {
                "test": val(1) if t == "loop_expression" else expr(cs[0]),
                "body": cmd(cs[-1]),
            }
        }
    if t == "let_declaration":
        return bind(text(field(n, "pattern")), expr(field(n, "value")))
    if t == "return_expression" and not cs:
        return "leave"
    if t == "break_expression" and not cs:
        return "stop"
    if t in ("assignment_expression", "compound_assignment_expr"):
        lhs, rhs = cs
        x = expr(rhs)
        if t.startswith("compound"):
            if (
                lhs.type == "index_expression"
                and lhs.named_children[1].type != "integer_literal"
            ):
                raise ValueError(text(n))
            x = binop(text(n.children[1])[:-1], expr(lhs), x)
        if lhs.type == "identifier":
            return {"assign": {"k": env[text(lhs)], "rhs": x}}
        return {"store": {"idx": expr(lhs)["load"]["idx"], "rhs": x}}
    if t == "call_expression":
        f, args = cs
        if text(f) == "io":
            return {"effect": {"x": expr(n)}}
        helper = helpers[text(f)]
        params = field(helper, "parameters").named_children
        if (
            len(params) != len(args.named_children)
            or text(args.named_children[-1]) != "io"
        ):
            raise ValueError(text(n))
        actual = args.named_children[:-1]
        # The state slice is the same store throughout a helper call.
        # Only allow direct forwarding in the first argument.
        if actual and text(actual[0]) == "s":
            if text(params[0]).replace(" ", "") != "s:&mut[u32]" or "s" in env:
                raise ValueError(text(n))
            params, actual = params[1:], actual[1:]
        values = list(map(expr, actual))
        saved = env
        env = {}
        init = [bind(text(field(p, "pattern")), v) for p, v in zip(params, values)]
        body = {"scope": {"body": cmd(field(helper, "body"))}}
        env = saved
        return seq(init + [body])
    raise ValueError((t, text(n)))


def lift(data):
    global slots, helpers, env
    root = parser.parse(data).root_node
    if root.has_error:
        raise ValueError("syntax")
    env = {"event": 0, "arg": 1}
    slots = 2
    helpers = {}
    for fn in root.named_children:
        if fn.type == "line_comment":
            continue
        if fn.type != "function_item":
            raise ValueError(text(fn))
        helpers[text(field(fn, "name"))] = fn
    entry = helpers.pop("program")
    body = cmd(field(entry, "body"))
    return {"slots": slots, "body": body}


def cases():
    for d in ["", "held", "partial"]:
        base = ROOT / "espbench" / d
        for row in json.loads((base / "results.json").read_text()):
            name = row["sketch"]
            if row.get("reference") == "repaired_three_records":
                continue
            path = (base if d else base / "ports") / (name + ".rt")
            folder = (
                ROOT / "build" / ("espbench-held" if d == "held" else "espbench") / name
            )
            if d == "partial":
                folder = folder / row["reference"]
            data = path.read_bytes()
            trace = (folder / "events.bin").read_bytes()
            if (
                hashlib.sha256(data).hexdigest() != row["port"]
                or hashlib.sha256(trace).hexdigest() != row["trace"]
            ):
                raise ValueError(name)
            yield dict(
                name=name, **lift(data), trace=list(struct.iter_unpack("<IIII", trace))
            )


if __name__ == "__main__":
    for obj in cases():
        print(json.dumps(obj, separators=(",", ":")))
