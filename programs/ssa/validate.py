"""Check untrusted Rattle text against LLVM, without importing the emitter."""

import sys, json, traceback, concurrent.futures as cf
from frontend import OUT, select, sha, manifest
from semantics import L, z, parser, need, get, text, fit, Rattle, Source, re


def single(t):
    return t.named_children[0] if t.type == "expression_statement" else t


def branch(t):
    t = single(t)
    need(t.type == "if_expression", ("expected branch", text(t)[:80]))
    return (
        get(t, "condition"),
        get(t, "consequence"),
        get(t, "alternative").named_children[0],
    )


def from_llvm(ctx, v):
    k = L.kind(v)
    if k in (0, 24):
        return [0, int(ctx.ids[v][1:])]
    if k == 18:
        return [1, L.constant(v)]
    if k == 20:
        return [1, 0]
    if k == 8:
        return [2, ctx.syms[L.name(v)]]
    raise ValueError("unknown phi input")


def from_rattle(t):
    rhs = text(t)
    if m := re.fullmatch(r"[av](\d+)", rhs):
        return [0, int(m[1])]
    if m := re.fullmatch(r"(\d+)u64", rhs):
        return [1, int(m[1])]
    if m := re.fullmatch(r"\(io\(1,(\d+),0\) as u64\)", rhs):
        return [2, int(m[1])]
    raise ValueError(("unknown capture", rhs))


class Check:
    def __init__(self, m, names):
        self.dl = L.layout(m)
        self.syms = {x: i for i, x in enumerate(names)}
        self.defs = {
            L.name(f): len(list(L.params(f)))
            for f in L.functions(m)
            if not L.is_decl(f)
        }
        self.imports = set(f for f in L.functions(m) if L.is_decl(f))
        self.stats = dict(
            ops=0,
            terms=0,
            edges=0,
            phi_writes=0,
            requests=0,
            queries=0,
            solver=0,
            exits=0,
        )
        self.graph = []
        self.ctors = []
        for g in L.globals_of(m):
            if L.name(g) == "llvm.global_ctors":
                self.ctors = [L.name(L.op(e, 1)) for e in L.args(L.get_init(g))]

    def same(self, x, y, assume=()):
        self.stats["queries"] += 1
        if isinstance(x, (int, str)):
            need(x == y, (x, y))
            return
        if x.eq(y):
            return
        eq = z.simplify(x == y)
        if z.is_true(eq):
            return
        q = z.SolverFor("QF_BV")
        q.set(timeout=10000)
        for pred in assume:
            q.add(pred)
        q.add(z.Not(eq))
        status = q.check()
        self.stats["solver"] += 1
        if status == z.unknown:
            raise RuntimeError(("inconclusive query", q.reason_unknown()))
        if status != z.unsat:
            raise ValueError(
                (
                    "unequal",
                    status,
                    str(x)[:220],
                    str(y)[:220],
                    str(q.model())[:200],
                )
            )

    def effects(self, a, d):
        need(len(a.trace) == len(d.trace), ("effects", a.trace[:2], d.trace[:2]))
        for x, y in zip(a.trace, d.trace, strict=True):
            need(len(x) == len(y) and x[0] == y[0], ("effect tag", x[0], y[0]))
            if x[0] in (7, 21, "function", 20, 22):
                self.stats["requests"] += 1
            for left, right in zip(x[1:], y[1:], strict=True):
                self.same(left, right, a.valid)
        for ok in d.valid:
            self.same(z.BoolVal(True), ok, a.valid)

    def step(self, v, stmts):
        self.stats["ops"] += 1
        k = L.opcode(v)
        a = Source(self)
        d = Rattle(self.env)
        val = a.eval(v)
        while a.trace and stmts and text(stmts[0]).startswith("io(6,"):
            d.value(stmts.pop(0))
        if k == "store" or k in ("landingpad", "resume", "unreachable"):
            for _ in a.trace:
                d.value(stmts.pop(0))
        if val is not None:
            t = single(stmts.pop(0))
            need(
                t.type == "assignment_expression"
                and text(get(t, "left")) == self.ids[v],
                ("write", text(t)[:80], self.ids[v]),
            )
            result = d.value(get(t, "right"))
            self.same(fit(val), result, a.valid)
        elif k not in ("store", "resume", "unreachable") and a.trace:
            d.value(stmts.pop(0))
        self.effects(a, d)

    def edge(self, origin, dest, stmts):
        self.stats["edges"] += 1
        expect = {}
        phi = []
        for v in L.instructions(dest):
            if L.opcode(v) != "phi":
                break
            chosen = [
                L.phi_value(v, j)
                for j in range(L.phi_count(v))
                if L.phi_block(v, j) == origin
            ]
            need(len(set(chosen)) == 1, "phi")
            a = Source(self)
            expect[self.ids[v]] = fit(a.val(chosen[0]))
            phi.append([int(self.ids[v][1:]), from_llvm(self, chosen[0])])
        n = len(expect)
        need(len(stmts) == 2 * n + 1, ("edge size", len(stmts), n))
        d = Rattle(self.env)
        temps = {}
        moves = []
        captures = []
        for t in stmts[:n]:
            need(t.type == "let_declaration", ("phi capture", text(t)))
            tmp = text(get(t, "pattern"))
            need(tmp.startswith("tv") and tmp not in temps, "repeated temporary")
            captures.append([int(tmp[2:]), from_rattle(get(t, "value"))])
            temps[tmp] = d.value(get(t, "value"))
        for t in stmts[n:-1]:
            node = single(t)
            need(node.type == "assignment_expression", "phi write")
            name = text(get(node, "left"))
            tmp = text(get(node, "right"))
            need(name in expect and tmp in temps, "unknown phi")
            self.same(expect.pop(name), temps.pop(tmp))
            moves.append([int(name[1:]), int(tmp[2:])])
        need(not expect and not temps and not d.trace and not d.valid, "impure phi")
        self.stats["phi_writes"] += n
        label = self.labels[dest]
        need(
            text(stmts[-1]) == f"bb = {label};",
            ("wrong target", label, text(stmts[-1])),
        )
        return dict(
            source=label,
            target=int(text(stmts[-1])[5:-1]),
            phi=phi,
            reads=captures,
            writes=moves,
        )

    def end(self, t, bk, xs):
        a = Source(self)
        d = Rattle(self.env)
        k = L.opcode(t)
        self.stats["terms"] += 1
        if k == "ret":
            expected = ["io(4,frame,0);"]
            if L.count(t):
                item = xs.pop(0)
                need(text(item).startswith("let result = "), "return value")
                self.same(fit(a.val(L.op(t, 0))), d.value(get(item, "value")))
                expected += ["return result;"]
            else:
                expected += ["return 0u64;"]
            need([text(x) for x in xs] == expected, "return protocol")
            choices = []
        elif k in ("unreachable", "resume"):
            need(
                [text(x) for x in xs] == ["0u64;", "return 0u64;"],
                "unreachable protocol",
            )
            choices = []
        elif k == "invoke" or (k == "br" and L.targets(t) == 1):
            choices = [self.edge(bk, L.target(t, 0), xs)]
        elif k == "br":
            (node,) = xs
            cond, l, r = branch(node)
            self.same(a.val(L.op(t, 0)) == 1, d.value(cond))
            choices = [
                self.edge(bk, L.target(t, j), side.named_children)
                for j, side in enumerate((l, r))
            ]
        elif k == "switch":
            choices = []
            key = a.val(L.op(t, 0))
            for j in range(1, L.targets(t)):
                (node,) = xs
                cond, l, r = branch(node)
                self.same(key == a.val(L.op(t, j * 2)), d.value(cond))
                choices.append(self.edge(bk, L.target(t, j), l.named_children))
                xs = [r] if r.type == "if_expression" else r.named_children
            choices.append(self.edge(bk, L.target(t, 0), xs))
        else:
            raise ValueError(("terminator", k))
        need(not d.trace and not d.valid, "impure terminator")
        if not choices:
            self.stats["exits"] += 1
        return choices

    def function(self, f, fn):
        name = L.name(f)
        body = get(fn, "body")
        items = body.named_children
        header = text(fn).split("{", 1)[0]
        self.ids = {a: f"a{i}" for i, a in enumerate(L.params(f))}
        need(
            header
            == f"fn fun{self.syms[name]}(io: fn(u32,u32,u32) -> u32"
            + "".join(", " + x + ": u64" for x in self.ids.values())
            + ") -> u64 ",
            header,
        )
        bs = list(L.blocks(f))
        self.labels = {bk: j for j, bk in enumerate(bs)}
        decls = ["let frame = io(3,0,0);", "let mut bb = 0u32;"]
        for bk in bs:
            for v in L.instructions(bk):
                if L.tk(L.ty(v)):
                    dest = f"v{len(self.ids)}"
                    self.ids[v] = dest
                    decls.append("let mut " + dest + " = 0u64;")
        self.env = {x: fit(z.BitVec(x, L.bits(L.ty(v)))) for v, x in self.ids.items()}
        self.env["frame"] = z.BitVec("frame", 32)
        need([text(x) for x in items[:-1]] == decls, "local slots")
        loop = single(items[-1])
        need(loop.type == "loop_expression", "dispatch loop")
        (node,) = get(loop, "body").named_children
        graph = []
        for index, bk in enumerate(bs):
            condition, arm, node = branch(node)
            need(text(condition) == f"bb == {index}", "dispatch mismatch")
            xs = [e for e in arm.named_children if e.type != "empty_statement"]
            ins = list(L.instructions(bk))
            try:
                for v in ins:
                    if L.opcode(v) not in ("phi", "ret", "br", "switch"):
                        self.step(v, xs)
                graph.append(self.end(ins[-1], bk, xs))
            except ValueError as e:
                raise ValueError((name, index, L.show(v)[:180], str(e)[:500])) from e
        need(
            [text(x) for x in node.named_children] == ["io(99,2,bb);", "return 0u64;"],
            "dispatch failure",
        )
        self.graph.append(graph)

    def verify(self, m, src):
        ast = parser.parse(src)
        need(not ast.root_node.has_error, "syntax")
        nodes = [x for x in ast.root_node.named_children if x.type != "line_comment"]
        entry = nodes.pop(0)
        need(
            text(entry).split("{", 1)[0]
            == "pub fn program(s: &mut [u32], event: u32, arg: u32, io: fn(u32,u32,u32) -> u32) ",
            "program ABI",
        )
        (node,) = get(entry, "body").named_children
        roots = [self.ctors, ["_Z5setupv"], ["_Z4loopv"]]
        if "_Z17onReceiveFunctionv" in self.defs:
            roots.append(["_Z17onReceiveFunctionv"])
        for i, group in enumerate(roots):
            condition, arm, node = branch(node)
            need(
                text(condition) == f"event == {i}"
                and [text(x) for x in arm.named_children]
                == [f"fun{self.syms[n]}(io);" for n in group],
                "handler entry",
            )
        need(
            [text(x) for x in node.named_children] == ["io(99,3,event);"], "event error"
        )
        for f, fn in zip(
            [f for f in L.functions(m) if not L.is_decl(f)], nodes, strict=True
        ):
            self.function(f, fn)


def controls(m, names, src):
    # Every edit must still parse and preserve the function and local names.
    # The checks run in memory, with unchanged LLVM input.
    rules = [
        ("handler", rb"event == 1 ", b"event == 11 "),
        (
            "service",
            rb"io\(7,(\d+),",
            lambda z: b"io(7," + str(int(z[1]) + 1).encode() + b",",
        ),
        ("argument", rb"io\(6,0,", b"io(6,1,"),
        ("arithmetic", rb"\.wrapping_add\(", b".wrapping_sub("),
        ("condition", rb"if (v\d+) != 0 ", rb"if \1 == 0 "),
        ("target", rb"bb = (\d+);", b"bb = 9999;"),
        ("phi", rb"let (tv\d+) = ([^;]+);", rb"let \1 = 9223372036854775807u64;"),
    ]
    failures = []
    for label, pattern, edit in rules:
        bad = re.sub(pattern, edit, src, count=1)
        if bad == src:
            continue
        need(not parser.parse(bad).root_node.has_error, "malformed control")
        try:
            Check(m, names).verify(m, bad)
        except ValueError:
            failures.append(label)
        else:
            raise ValueError(("undetected mutation", label))
    return failures


def check(i):
    d = OUT / f"{i:03}"
    raw = (d / "source.ll").read_bytes()
    partition = manifest()[i - 1]["split"]
    published = next(
        x
        for x in json.loads(
            (
                OUT.parent.parent / "programs/ssa" / (partition + "-results.json")
            ).read_bytes()
        )
        if x["index"] == i
    )
    src = (d / "Program.rt").read_bytes()
    need(
        (sha(raw), sha(src)) == (published["ir"], published["source"]), "artifact drift"
    )
    data, names, _ = L.prepare(raw)
    ctx, m = L.parse(data)
    try:
        L.scalarize(m)
        c = Check(m, names)
        c.verify(m, src)
        mutants = controls(m, names, src)
        graph = json.dumps(c.graph, separators=(",", ":")).encode()
        (d / "graph.json").write_bytes(graph)
        return dict(
            index=i,
            ir=sha(raw),
            source=sha(src),
            graph=sha(graph),
            rejected=mutants,
            **c.stats,
        )
    finally:
        L.close(ctx, m)


def attempt(i):
    try:
        row = check(i)
        print(i, "checked", row["terms"], row["solver"], flush=True)
        return row
    except Exception as e:
        print(i, "FAILED", repr(e)[:520], flush=True)
        (OUT / f"{i:03}" / "error.log").write_text(traceback.format_exc())
        return dict(index=i, error=str(e))


if __name__ == "__main__":
    manifest()
    split = sys.argv[1]
    with cf.ProcessPoolExecutor(5) as p:
        rows = list(p.map(attempt, select(split)))
    if any("error" in r for r in rows):
        sys.exit(1)
    if split in ("dev", "held"):
        (OUT / (split + "-static.json")).write_text(json.dumps(rows, indent=2) + "\n")
