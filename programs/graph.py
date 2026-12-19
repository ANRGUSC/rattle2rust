"""Lower intra-procedural C++ control to labelled, open transition systems."""

import hashlib, json, sys
from pathlib import Path
from tree_sitter import Language, Parser
import tree_sitter_cpp as cpp

HERE = Path(__file__).resolve().parent
PARSER = Parser(Language(cpp.language()))


def field(n, key):
    return n.child_by_field_name(key)


def functions(node):
    if node.type == "function_definition":
        yield node
        return
    for child in node.named_children:
        yield from functions(child)


def extract(data):
    root = PARSER.parse(data).root_node
    nodes = [None]
    entries = []

    def emit(n, yes, no=None, kind="effect"):
        pc = len(nodes)
        nodes.append(
            dict(
                kind=kind,
                syntax=n.type,
                line=n.start_point.row + 1,
                start=n.start_byte,
                end=n.end_byte,
                yes=yes,
                no=yes if no is None else no,
            )
        )
        return pc

    def block(n, k, br=None, again=None):
        t = n.type
        if t == "compound_statement":
            for c in reversed(n.named_children):
                k = block(c, k, br, again)
            return k
        if t in ("comment", ";"):
            return k
        if n.has_error:
            return emit(n, k, kind="opaque")
        if t == "if_statement":
            a = field(n, "consequence")
            b = field(n, "alternative")
            return emit(
                field(n, "condition"),
                block(a, k, br, again),
                block(b.named_children[-1], k, br, again) if b else k,
                "guard",
            )
        if t in ("while_statement", "for_statement", "do_statement"):
            cond = field(n, "condition")
            pc = emit(cond or n, 0, k, "guard" if cond else "always")
            update = field(n, "update")
            tail = emit(update, pc) if update else pc
            body = block(field(n, "body"), tail, k, tail)
            nodes[pc]["yes"] = body
            if cond is None:
                nodes[pc]["no"] = body
            if t == "do_statement":
                return body
            init = field(n, "initializer")
            return emit(init, pc) if init else pc
        if t == "return_statement":
            return emit(n, 0, kind="return")
        if t == "break_statement" and br is not None:
            return emit(n, br, kind="break")
        if t == "continue_statement" and again is not None:
            return emit(n, again, kind="continue")
        if t in ("expression_statement", "declaration"):
            return emit(n, k)
        return emit(n, k, kind="opaque")

    for f in functions(root):
        body = field(f, "body")
        decl = field(f, "declarator")
        if body is None or decl is None:
            continue
        entries.append(
            dict(
                signature=decl.text.decode(),
                line=f.start_point.row + 1,
                pc=block(body, 0),
            )
        )
    if not entries or len(nodes) >= 65536:
        raise ValueError("graph size")
    return dict(entries=entries, nodes=nodes, parse_error=root.has_error)


def build(sdk, split):
    manifest = json.loads((HERE / "frozen.json").read_text())
    for i, r in enumerate(manifest["programs"]):
        if r["split"] != split:
            continue
        data = (sdk / r["path"]).read_bytes()
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != r["blob"]:
            raise ValueError(r)
        obj = extract(data)
        yield dict(index=i, **r, **obj)


if __name__ == "__main__":
    for obj in build(Path(sys.argv[1]), sys.argv[2]):
        print(json.dumps(obj))
