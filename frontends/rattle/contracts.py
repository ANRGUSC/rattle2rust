"""Elaborate a small, closed grammar of scalar contract *clauses* into portable terms."""

from dataclasses import dataclass
import re
from contracts.core import N, B, P, Contract, ref, node, literal

INFIX = {
    "↔": (1, "pIff"),
    "×": (2, "pBoth"),
    "≡": (3, None),
    "≤": (3, "pLe"),
    "<": (3, "pLt"),
    "+": (4, "nPlus"),
    "-": (4, "nMinus"),
    "*": (5, "nTimes"),
    "/": (5, "nDiv"),
    "%": (5, "nRem"),
}
SCALARS = {"u32": N, "bool": B}


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Clause:
    def __init__(self, text, env):
        self.env = env
        self.ts = re.findall(r"[A-Za-z_][A-Za-z0-9_]*|[0-9]+|[^\s]", text) + [None]
        self.pos = 0

    def pop(self):
        t = self.ts[self.pos]
        require(t is not None, "unexpected end of clause")
        self.pos += 1
        return t

    def expr(self, minimum=0):
        word = self.pop()
        if word == "(":
            a = self.expr()
            require(self.pop() == ")", "unbalanced parentheses")
        elif word in self.env:
            a = self.env[word]
        elif word in ("true", "false"):
            a = node("bYes" if word == "true" else "bNo")
        elif word.isdecimal() and word.isascii():
            a = literal(int(word))
        elif word == "not":
            a = node("bNeg", self.expr(6))
        elif word == "eqb":
            a = node("bSame", self.expr(6), self.expr(6))
        elif word == "cond":
            test, left, right = (self.expr(6) for _ in range(3))
            a = node("nPick" if left.sort == N else "bPick", test, left, right)
        else:
            raise ValueError("unresolved contract name " + word)
        while self.ts[self.pos] in INFIX:
            strength, op = INFIX[self.ts[self.pos]]
            if strength < minimum:
                break
            self.pop()
            b = self.expr(strength + 1)
            if op is None:
                op = "pEqN" if a.sort == N else "pEqB"
            a = node(op, a, b)
        return a

    def read(self):
        e = self.expr()
        require(
            self.ts[self.pos] is None and e.sort == P,
            "expected exactly one proposition",
        )
        return e


@dataclass(frozen=True)
class Binding:
    name: str
    args: tuple
    clauses: tuple
    contract: Contract

    def raw(self, kind):
        return [v for k, v in self.clauses if k == kind]


def elaborate(fn, source, mode):
    """Keep verbatim AnTT independent of the AST that will be checked against it."""
    args = tuple(fn.args)
    require(
        not set(args).intersection({"not", "cond", "eqb", "true", "false", "result"}),
        "shadowed builtin",
    )
    types = tuple(SCALARS[t] for t in fn.args.values())
    env = {n: ref(i, t) for i, (n, t) in enumerate(zip(args, types), 1)}
    result = SCALARS[fn.ret]
    raw = tuple(
        (m[1], m[2].strip())
        for m in re.finditer(
            r"\b(requires|ensures)\s*(?:[A-Za-z_]\w*\s*)?\{([^{}]+)\}", source
        )
    )
    require(
        len(raw) == len(fn.clauses)
        and all(
            k == k2 and "".join(t.split()) == "".join(t2.split())
            for (k, t), (k2, _, t2) in zip(raw, fn.clauses)
        ),
        "clause extraction mismatch",
    )

    def clauses(kind):
        exprs = [Clause(t, env).read() for k, t in raw if k == kind]
        if not exprs:
            return node("pTop")
        a = exprs[-1]
        for e in reversed(exprs[:-1]):
            a = node("pBoth", e, a)
        return a

    pre = clauses("requires")
    env["result"] = ref(0, result)
    post = clauses("ensures")
    return Binding(fn.name, args, raw, Contract(types, result, pre, post, mode))
