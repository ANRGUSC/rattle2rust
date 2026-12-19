"""Executable reference semantics and separate path-sensitive symbolic checks."""

import z3 as z
from .front import *


def run(e, d):
    op = e.op
    if op == "var":
        return d[e.args[0]]
    if op in ("num", "bool"):
        return e.args[0]
    a = run(e.args[0], d)
    if op == "if":
        return run(e.args[1 if a else 2], d)
    if op in ("seq", "array"):
        for child in e.args[1:]:
            a = run(child, d)
        return a
    if op == "!":
        return not a if e.ty == B else M - 1 - a
    if op == "&&" and not a:
        return False
    if op == "||" and a:
        return True
    b = run(e.args[1], d)
    if op in ["<<", ">>"]:
        demand(b < 32, "shift")
    if op in ["+", "-", "*"]:
        v = {"+": a + b, "-": a - b, "*": a * b}[op]
        demand(0 <= v < M, "overflow")
        return v
    if op == "/":
        return a // b
    if op == "%":
        return a % b
    if op == "abs_diff":
        return abs(a - b)
    if op == "midpoint":
        return (a + b) // 2
    n = b % 32
    return {
        "&&": a and b,
        "||": a or b,
        "==": a == b,
        "!=": a != b,
        ">": a > b,
        "<": a < b,
        ">=": a >= b,
        "<=": a <= b,
        "&": a & b,
        "|": a | b,
        "^": a ^ b,
        "wrapping_add": (a + b) % M,
        "wrapping_mul": (a * b) % M,
        "wrapping_sub": (a - b) % M,
        "saturating_add": min(M - 1, a + b),
        "saturating_sub": max(0, a - b),
        "min": min(a, b),
        "max": max(a, b),
        "<<": (a << n) % M,
        ">>": a >> n,
        "wrapping_shl": (a << n) % M,
        "wrapping_shr": a >> n,
        "rotate_left": ((a << n) | (a >> (32 - n))) % M,
        "rotate_right": ((a >> n) | (a << (32 - n))) % M,
    }[op]


def symbolic(e, d, checks, path=True):
    op = e.op
    if op == "var":
        return d[e.args[0]]
    if op == "num":
        return z.BitVecVal(e.args[0], 32)
    if op == "bool":
        return z.BoolVal(e.args[0])

    def walk(i, p=path):
        return symbolic(e.args[i], d, checks, p)

    a = walk(0)
    if op in ("seq", "array"):
        for i in range(1, len(e.args)):
            a = walk(i)
        return a
    if op == "if":
        return z.If(a, walk(1, z.And(path, a)), walk(2, z.And(path, z.Not(a))))
    if op == "!":
        return z.Not(a) if e.ty == B else ~a
    if op == "&&":
        return z.And(a, walk(1, z.And(path, a)))
    if op == "||":
        return z.Or(a, walk(1, z.And(path, z.Not(a))))
    b = walk(1)
    if op == "==":
        return a == b
    if op == "!=":
        return a != b

    def check(c):
        checks.append(z.Implies(path, c))

    if op == "+":
        check(z.BVAddNoOverflow(a, b, False))
    if op == "-":
        check(z.UGE(a, b))
    if op == "*":
        check(z.BVMulNoOverflow(a, b, False))
    if op in ["<<", ">>"]:
        check(z.ULT(b, 32))
    if op in ["/", "%"]:
        check(b != 0)
    if op == "abs_diff":
        return z.If(z.ULT(a, b), b - a, a - b)
    if op == "midpoint":
        return z.Extract(32, 1, z.ZeroExt(1, a) + z.ZeroExt(1, b))
    return {
        "<": lambda: z.ULT(a, b),
        ">": lambda: z.UGT(a, b),
        "<=": lambda: z.ULE(a, b),
        ">=": lambda: z.UGE(a, b),
        "+": lambda: a + b,
        "-": lambda: a - b,
        "*": lambda: a * b,
        "/": lambda: z.UDiv(a, b),
        "%": lambda: z.URem(a, b),
        "<<": lambda: a << b,
        ">>": lambda: z.LShR(a, b),
        "&": lambda: a & b,
        "|": lambda: a | b,
        "^": lambda: a ^ b,
        "wrapping_add": lambda: a + b,
        "wrapping_mul": lambda: a * b,
        "wrapping_sub": lambda: a - b,
        "wrapping_shl": lambda: a << (b & 31),
        "wrapping_shr": lambda: z.LShR(a, b & 31),
        "saturating_add": lambda: z.If(z.ULT(a + b, a), -1, a + b),
        "saturating_sub": lambda: z.If(z.ULT(a, b), 0, a - b),
        "min": lambda: z.If(z.ULT(a, b), a, b),
        "max": lambda: z.If(z.ULT(a, b), b, a),
        "rotate_left": lambda: z.RotateLeft(a, b),
        "rotate_right": lambda: z.RotateRight(a, b),
    }[op]()


# Contracts use unbounded naturals. Only a deliberately small grammar is accepted.
def formula(text, env):
    if " × " in text:
        parts = text.split(" × ")
        demand(
            all(t.startswith("( ") and t.endswith(" )") for t in parts),
            "contract conjunction",
        )
        vals = [formula(t[2:-2], env) for t in parts]
        return z.And(*vals) if any(z.is_expr(v) for v in vals) else all(vals)

    def boolean(n):
        if n in ("true", "false"):
            return n == "true"
        demand(
            n in env and (type(env[n]) == bool or z.is_bool(env[n])),
            "boolean term " + n,
        )
        return env[n]

    if m := re.fullmatch(r"(\w+) ≡ (\w+)", text):
        a, b = m.groups()
        if any(
            t in ("true", "false") or type(env.get(t)) == bool or z.is_bool(env.get(t))
            for t in (a, b)
        ):
            return boolean(a) == boolean(b)
    if m := re.fullmatch(r"result ≡ cond (\w+) (\w+) \( not (\w+) \)", text):
        a, b, c = map(boolean, m.groups())
        return boolean("result") == z.If(a, b, z.Not(c))

    def atom(s):
        if re.fullmatch("[0-9]+", s):
            demand(int(s) <= M, "contract constant")
            return int(s)
        demand(
            s in env and type(env[s]) != bool and not z.is_bool(env[s]),
            "contract term " + s,
        )
        a = env[s]
        return z.ZeroExt(34, a) if z.is_bv(a) else a

    if m := re.fullmatch(r"\( result ≡ true \) ↔ \( (\w+) ≤ (\w+) \)", text):
        a, b = m.groups()
        demand("result" in env and z.is_bool(env["result"]), "expected boolean")
        return env["result"] == (atom(a) <= atom(b))
    if m := re.fullmatch(r"result ≡ eqb \( (\w+) / (\w+) % 2 \) 1", text):
        a, b = m.groups()
        demand(
            "result" in env and z.is_bool(env["result"]) and a in env and b in env,
            "expected boolean",
        )
        return z.And(env[b] != 0, env["result"] == ((z.UDiv(env[a], env[b]) & 1) == 1))

    def bv(n):
        return z.BitVecVal(n, 66) if type(n) == int else n

    def term(s):
        if m := re.fullmatch(r"\( (\w+) / (\d+) \) % (\d+)", s):
            x = atom(m[1])
            d, k = int(m[2]), int(m[3])
            demand(0 < d <= M and 0 < k <= M, "invalid field divisor")
            return z.URem(z.UDiv(x, d), k) if z.is_bv(x) else (x // d) % k
        if m := re.fullmatch(r"(\w+) - (\w+)", s):
            a, b = map(atom, m.groups())
            return z.If(a >= b, a - b, 0) if z.is_expr(a >= b) else max(a - b, 0)
        if m := re.fullmatch(r"cond (\w+) (\w+) (\w+)", s):
            flag = boolean(m[1])
            a, b = atom(m[2]), atom(m[3])
            return z.If(flag, bv(a), bv(b)) if z.is_expr(flag) else (a if flag else b)

        if m := re.fullmatch(r"(\w+) % 65536 \* 65536 \+ (\w+) / 65536", s):
            a, b = map(atom, m.groups())
            return (
                a % 65536 * 65536 + b / 65536
                if z.is_expr(b)
                else a % 65536 * 65536 + b // 65536
            )
        if m := re.fullmatch(r"(\w+) \* 3 \+ 8", s):
            return atom(m[1]) * 3 + 8
        if m := re.fullmatch(r"cond \( ltb (\w+) (\w+) \) (\w+) (\w+)", s):
            a, b, c, d = map(atom, m.groups())
            return (
                z.If(a < b, bv(c), bv(d)) if z.is_expr(a < b) else (c if a < b else d)
            )
        if m := re.fullmatch(r"(\w+) ([+*]) (\w+)", s):
            a, op, b = m.groups()
            return atom(a) + atom(b) if op == "+" else atom(a) * atom(b)
        return atom(s)

    m = re.fullmatch(r"(.+) (≡|≤|<|>|≥|≢) (.+)", text)
    demand(m, "unknown contract " + text)
    l, op, r = m.groups()
    a = term(l)
    b = term(r)
    return {"≡": a == b, "≤": a <= b, "<": a < b, ">": a > b, "≥": a >= b, "≢": a != b}[
        op
    ]


def allowed(f, d):
    d = {k: (bool(v) if f.args[k] == B else v) for k, v in d.items()}
    return all(formula(t, d) for k, _, t in f.clauses if k == "requires")


def validate(f, candidate=None):
    env = {n: z.BitVec(n, 32) if t == U else z.Bool(n) for n, t in f.args.items()}
    s = z.Solver()
    s.set(timeout=5000)
    for k, _, t in f.clauses:
        if k == "requires":
            s.add(formula(t, env))
    demand(s.check() == z.sat, "empty or undecided domain")
    model = s.model()
    witness = {
        n: (
            model.eval(v, model_completion=True).as_long()
            if z.is_bv(v)
            else z.is_true(model.eval(v, model_completion=True))
        )
        for n, v in env.items()
    }
    checks = []
    v = symbolic(f.body, env, checks)
    for k, _, t in f.clauses:
        if k == "ensures":
            checks.append(formula(t, dict(env, result=v)))
    if candidate is not None:
        checks.append(v == symbolic(candidate, env, checks))
    if checks:
        s.add(z.Not(z.And(*checks)))
        res = s.check()
        if res != z.unsat:
            raise ValueError(
                "safety, contract or equivalence check failed: "
                + str(s.model() if res == z.sat else res)
            )
    return witness
