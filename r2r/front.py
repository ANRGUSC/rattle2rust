"""Closed scalar fragment. Reject unrecognized syntax before lowering."""

from dataclasses import dataclass
import re

U = "u32"
B = "bool"
M = 2**32


@dataclass(frozen=True)
class E:
    op: str
    args: tuple
    ty: str = U


@dataclass
class Fn:
    name: str
    args: dict
    ret: str
    body: E
    clauses: list
    attrs: list
    src: str


def demand(ok, why):
    if not ok:
        raise ValueError(why)


def num(n):
    demand(0 <= n < M, "literal out of range")
    return E("num", (n,))


def binary(op, a, b):
    t = B if op in ["&&", "||"] else a.ty if op in ["==", "!="] else U
    demand(t in (U, B) and a.ty == b.ty == t, "operand type for " + op)
    return E(op, (a, b), B if op in comparisons or t == B else U)


comparisons = "== != < <= > >=".split()
levels = ["||", "&&", "== != < <= > >=", "|", "^", "&", "<< >>", "+ -", "* / %"]
prec = {s: i + 1 for i, l in enumerate(levels) for s in l.split()}
methods = "wrapping_add wrapping_sub wrapping_mul wrapping_shl wrapping_shr saturating_add saturating_sub min max rotate_left rotate_right abs_diff midpoint".split()


def subst(e, m):
    if e.op == "var":
        return m[e.args[0]]
    return E(e.op, tuple(subst(x, m) if isinstance(x, E) else x for x in e.args), e.ty)


def select(c, a, b):
    demand(c.ty == B and a.ty in (U, B) and a.ty == b.ty, "if types")
    return E("if", (c, a, b), a.ty)


class Parser:
    def __init__(self, s):
        self.src = s
        self.ts = re.findall(
            r"//[^\n]*|0x[0-9a-fA-F_]+(?:u32)?|[0-9][0-9_]*(?:u32)?|[a-zA-Z_]\w*|->|=>|==|!=|<=|>=|<<|>>|&&|\|\||\.\.|\+=|-=|\S",
            s,
        )
        self.ts = [t for t in self.ts if not t.startswith("//")] + [None]
        self.i = 0
        self.fs = {}

    def peek(self):
        return self.ts[self.i]

    def take(self, t=None):
        a = self.peek()
        demand(
            a is not None and (t is None or a == t),
            f"expected {t}, found {a} at token {self.i}",
        )
        self.i += 1
        return a

    def eat(self, t):
        if self.peek() == t:
            self.take()
            return True
        return False

    def ident(self):
        t = self.take()
        demand(
            re.fullmatch("[a-zA-Z_][a-zA-Z0-9_]*", t)
            and t
            not in "unsafe if else while fn let mut as return result true false self mod type const _".split(),
            "identifier " + t,
        )
        return t

    def ty(self):
        t = self.take()
        demand(t in (U, B), "type " + t)
        return t

    def seq(self, f, stop):
        out = []
        while not self.eat(stop):
            out.append(f())
            if not self.eat(","):
                self.take(stop)
                break
        return out

    def one(self):
        start = self.i
        attrs = []
        while self.eat("#"):
            self.take("[")
            a = self.take()
            demand(a in ("total", "inline"), "attribute " + a)
            if a == "inline" and self.eat("("):
                self.take("always")
                self.take(")")
                a += "(always)"
            self.take("]")
            attrs.append(a)
        self.eat("pub")
        if self.eat("const"):
            attrs.append("const")
        self.take("fn")
        name = self.ident()
        self.take("(")

        def param():
            n = self.ident()
            self.take(":")
            return n, self.ty()

        args = self.seq(param, ")")
        demand(len(dict(args)) == len(args) <= 3 and name not in self.fs, "signature")
        self.take("->")
        ret = self.ty()
        clauses = []
        while self.peek() in ("requires", "ensures"):
            k = self.take()
            label = "" if self.peek() == "{" else self.ident()
            self.take("{")
            c = []
            while not self.eat("}"):
                c.append(self.take())
            clauses.append((k, label, " ".join(c)))
        env = {n: E("var", (n,), t) for n, t in args}
        body = self.block(env)
        demand(body.ty == ret, "return type")
        f = Fn(name, dict(args), ret, body, clauses, attrs, self.src)
        self.fs[name] = f
        return f

    def block(self, env):
        self.take("{")
        env = env.copy()
        mutable = set()
        effects = []

        def assignment():
            n = self.ident()
            demand(n in mutable, "immutable " + n)
            op = self.take()
            demand(op in ("=", "+=", "-="), "assignment")
            v = self.expr(env)
            self.take(";")
            demand(v.ty == env[n].ty, "assignment type")
            env[n] = v if op == "=" else binary(op[0], env[n], v)
            effects.append(env[n])

        while True:
            if self.eat("let"):
                if self.eat("("):
                    names = self.seq(self.ident, ")")
                    self.take("=")
                    self.take("(")
                    xs = self.seq(lambda: self.expr(env), ")")
                    self.take(";")
                    demand(
                        len(names) == len(set(names)) == len(xs)
                        and all(n not in env for n in names),
                        "tuple binding",
                    )
                    env.update(zip(names, xs))
                    effects.extend(xs)
                    continue
                mut = self.eat("mut")
                n = self.ident()
                demand(n not in env, "shadowing")
                if mut:
                    mutable.add(n)
                ty = self.ty() if self.eat(":") else None
                self.take("=")
                v = self.expr(env)
                self.take(";")
                demand(ty is None or ty == v.ty, "binding type")
                env[n] = v
                effects.append(v)
            elif self.eat("while"):
                # A counted loop has exactly one unit step, at the end, with no early exits.
                n = self.ident()
                demand(
                    n in mutable and env[n].op == "num", "while needs a literal counter"
                )
                start = env[n].args[0]
                self.take("<")
                end = int(self.take())
                demand(0 <= start < end <= 32, "while unroll bound")
                self.take("{")
                at = self.i
                for i in range(start, end):
                    self.i = at
                    env[n] = num(i)
                    while self.peek() != n:
                        assignment()
                    for tok in (n, "+=", "1", ";", "}"):
                        self.take(tok)
                env[n] = num(end)
            elif self.eat("for"):
                n = self.ident()
                demand(n not in env, "shadowing")
                self.take("in")
                self.take("0")
                self.take("..")
                count = int(self.take())
                demand(1 <= count <= 32, "unroll bound")
                self.take("{")
                at = self.i
                for i in range(count):
                    self.i = at
                    env[n] = num(i)
                    while not self.eat("}"):
                        assignment()
                del env[n]
            elif self.peek() in mutable and self.ts[self.i + 1] in ("=", "+=", "-="):
                assignment()
            else:
                break
        a = self.expr(env)
        self.take("}")
        # Preserve definedness even for dead assignments.
        return E("seq", (*effects, a), a.ty) if effects else a

    def expr(self, env, p=0):
        t = self.take()
        if t == "match":
            key = self.expr(env)
            self.take("{")
            arms = []
            while not self.eat("_"):
                val = num(int(self.take().replace("_", ""), 0))
                self.take("=>")
                arms.append((val, self.expr(env)))
                self.take(",")
            self.take("=>")
            a = self.expr(env)
            self.eat(",")
            self.take("}")
            for val, branch in reversed(arms):
                a = select(binary("==", key, val), branch, a)
        elif t == "if":
            c = self.expr(env)
            a = self.block(env)
            self.take("else")
            a = select(
                c, a, self.expr(env, 99) if self.peek() == "if" else self.block(env)
            )
        elif t == "(":
            a = self.expr(env)
            self.take(")")
        elif t == "!":
            x = self.expr(env, 99)
            demand(x.ty in (U, B), "unary operand")
            a = E("!", (x,), x.ty)
        elif t == "[":
            xs = self.seq(lambda: self.expr(env), "]")
            demand(xs and all(x.ty == U for x in xs), "array")
            a = E("array", tuple(xs), "array")
        elif t in ["true", "false"]:
            a = E("bool", (t == "true",), B)
        elif t[0].isdigit():
            a = num(int(t.removesuffix("u32").replace("_", ""), 0))
        elif t == "u32" and self.eat(":"):
            self.take(":")
            ctor = self.take()
            demand(
                ctor in ["from_be_bytes", "from_le_bytes", "from_ne_bytes"],
                "byte conversion",
            )
            self.take("(")
            a = env.get(self.ident())
            demand(a is not None and a.ty == U, "byte conversion input")
            self.take(".")
            self.take(ctor.replace("from_", "to_"))
            self.take("(")
            self.take(")")
            self.take(")")
        elif t in env:
            a = env[t]
        elif t in self.fs:
            f = self.fs[t]
            self.take("(")
            xs = self.seq(lambda: self.expr(env), ")")
            demand(
                not f.clauses and [x.ty for x in xs] == list(f.args.values()),
                "callee contract or arguments",
            )
            a = E("seq", (*xs, subst(f.body, dict(zip(f.args, xs)))), f.ret)
        else:
            raise ValueError("unsupported name " + t)
        compared = False
        while True:
            if self.eat("."):
                m = self.take()
                if m == "cmp":
                    self.take("(")
                    self.take("&")
                    b = env.get(self.ident())
                    self.take(")")
                    self.take(".")
                    mode = self.take()
                    self.take("(")
                    self.take(")")
                    demand(
                        b is not None
                        and a.ty == b.ty == U
                        and mode in ("is_le", "is_ge"),
                        "comparison",
                    )
                    a = binary("<=" if mode == "is_le" else ">=", a, b)
                    continue
                checked = {
                    "checked_add": "+",
                    "checked_sub": "-",
                    "checked_mul": "*",
                    "checked_div": "/",
                    "checked_rem": "%",
                }
                if m in checked or m == "checked_neg":
                    self.take("(")
                    if m == "checked_neg":
                        a = binary("-", num(0), a)
                    else:
                        a = binary(checked[m], a, self.expr(env))
                    self.take(")")
                    self.take(".")
                    self.take("unwrap")
                    self.take("(")
                    self.take(")")
                    continue
                demand(m in methods, "method " + m)
                self.take("(")
                b = self.expr(env)
                self.take(")")
                a = binary(m, a, b)
            elif self.eat("["):
                i = self.expr(env)
                self.take("]")
                demand(
                    a.op == "array" and i.op == "num" and i.args[0] < len(a.args),
                    "static index",
                )
                a = E("seq", (a, a.args[i.args[0]]))
            elif prec.get(self.peek(), 0) > p:
                op = self.take()
                if op in comparisons:
                    demand(not compared, "chained comparison")
                    compared = True
                a = binary(op, a, self.expr(env, prec[op]))
            else:
                return a


def parse(s):
    p = Parser(s)
    out = [p.one()]
    while p.peek() is not None:
        out.append(p.one())
    return out
