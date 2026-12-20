"""Symbolic execution of the lifted Step.rt AST against a separate bit-vector ISA.
Run with z3-solver. All arrays are word indexed. No sampling or path cutoffs.
"""

from pathlib import Path
import sys, json
import z3 as z

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from lift import lift

W = z.BitVecSort(32)
# Only use division on nonzero divisors. Prove the reduction for arbitrary
# shared unsigned quotient/remainder functions, including the RV32 ones.
quo = z.Function("quo", W, W, W)
remu = z.Function("remu", W, W, W)
M = z.Array("state", W, W)
D, A, B = [z.ZeroExt(27, v) for v in z.BitVecs("rd rs1 rs2", 5)]
K, I = z.BitVecs("imm index", 32)


def lit(n):
    return z.BitVecVal(n, 32)


def boolean(b):
    return z.If(b, lit(1), lit(0))


class Executor:
    def __init__(self, event, k):
        self.reg = {0: event, 1: k}
        self.state = M
        self.path = z.BoolVal(True)
        self.bad = []

    def demand(self, t):
        self.bad.append(z.And(self.path, z.Not(t)))

    def expr(self, e):
        ((tag, x),) = e.items()
        if tag == "val":
            return lit(x["n"])
        if tag == "localVar":
            return self.reg[x["k"]]
        if tag == "load":
            i = self.expr(x["idx"])
            self.demand(z.ULT(i, 131105))
            return self.state[i]
        if tag == "choose":
            test = self.expr(x["test"]) != 0
            p = self.path
            self.path = z.And(p, test)
            yes = self.expr(x["yes"])
            self.path = z.And(p, z.Not(test))
            no = self.expr(x["no"])
            self.path = p
            return z.If(test, yes, no)
        if tag != "bin":
            raise ValueError(tag)
        o = x["op"]
        a = self.expr(x["a"])
        p = self.path
        if o == "&&":
            self.path = z.And(p, a != 0)
        if o == "||":
            self.path = z.And(p, a == 0)
        b = self.expr(x["b"])
        self.path = p
        if o in ("/", "%"):
            self.demand(b != 0)
        if o in ("<<", ">>"):
            self.demand(z.ULT(b, 32))
        if o == "-":
            self.demand(z.UGE(a, b))
        if o == "+":
            self.demand(z.BVAddNoOverflow(a, b, False))
        if o == "*":
            self.demand(z.BVMulNoOverflow(a, b, False))
        return {
            "+": lambda: a + b,
            "-": lambda: a - b,
            "*": lambda: a * b,
            "wrapping_add": lambda: a + b,
            "wrapping_sub": lambda: a - b,
            "wrapping_mul": lambda: a * b,
            "/": lambda: quo(a, b),
            "%": lambda: remu(a, b),
            "&": lambda: a & b,
            "|": lambda: a | b,
            "<<": lambda: a << b,
            ">>": lambda: z.LShR(a, b),
            "==": lambda: boolean(a == b),
            "!=": lambda: boolean(a != b),
            "<": lambda: boolean(z.ULT(a, b)),
            ">": lambda: boolean(z.UGT(a, b)),
            ">=": lambda: boolean(z.UGE(a, b)),
            "<=": lambda: boolean(z.ULE(a, b)),
            "&&": lambda: z.If(a == 0, lit(0), b),
            "||": lambda: z.If(a != 0, lit(1), b),
        }[o]()

    def cmd(self, c):
        if c == "skip" or z.is_false(self.path):
            return
        if c == "leave":
            self.path = z.BoolVal(False)
            return
        ((tag, x),) = c.items()
        if tag == "seq":
            self.cmd(x["p"])
            self.cmd(x["q"])
        elif tag == "assign":
            k = x["k"]
            self.reg[k] = z.simplify(
                z.If(self.path, self.expr(x["rhs"]), self.reg.get(k, lit(0)))
            )
        elif tag == "store":
            i = self.expr(x["idx"])
            self.demand(z.ULT(i, 131105))
            self.state = z.simplify(
                z.If(self.path, z.Store(self.state, i, self.expr(x["rhs"])), self.state)
            )
        elif tag == "cond":
            p = self.path
            t = self.expr(x["test"]) != 0
            self.path = z.simplify(z.And(p, t))
            self.cmd(x["yes"])
            q = self.path
            self.path = z.simplify(z.And(p, z.Not(t)))
            self.cmd(x["no"])
            self.path = z.simplify(z.Or(q, self.path))
        else:
            raise ValueError(tag)


def spec(op, imm):
    x, y, pc = M[A], K if imm else M[B], M[32]
    nextpc = pc + 4
    sh = y & 31
    dst = None
    mem = M

    # Signed quotient truncates towards zero; remainder follows the dividend.
    def magnitude(v):
        return z.If(v < 0, -v, v)

    ax, ay = magnitude(x), magnitude(y)
    quot = quo(ax, ay)
    rem = remu(ax, ay)
    if op < 15:
        dst = [
            x + y,
            x - y,
            x << sh,
            boolean(z.ULT(x, y)),
            boolean(x < y),
            x ^ y,
            z.LShR(x, sh),
            x >> sh,
            x | y,
            x & y,
            x * y,
            z.If(y == 0, lit(-1), z.If((x ^ y) < 0, -quot, quot)),
            z.If(y == 0, lit(-1), quo(x, y)),
            z.If(y == 0, x, z.If(x < 0, -rem, rem)),
            z.If(y == 0, x, remu(x, y)),
        ][op]
    elif op == 16:
        dst = pc + K
    elif op in (17, 18):
        dst = nextpc
        nextpc = pc + K if op == 17 else (x + K) & ~1
    elif 19 <= op <= 24:
        take = [x == y, x != y, x < y, x >= y, z.ULT(x, y), z.UGE(x, y)][op - 19]
        nextpc = z.If(take, pc + K, nextpc)
    elif 25 <= op <= 32:
        addr = x + K
        width = [1, 2, 4, 1, 2, 1, 2, 4][op - 25]
        good = z.And(
            z.UGE(addr, 131072 if op >= 30 else 65536),
            z.ULT(addr, 524288),
            addr & (width - 1) == 0,
        )
        idx = z.LShR(addr, 2) + 33
        old = M[idx]
        # Independent byte-lane selection via extraction and concatenation.
        update = old
        for off in range(0, 4, width):
            lo = off * 8
            hi = lo + 8 * width - 1
            lane = z.Extract(hi, lo, old)
            if op < 30:
                change = (z.SignExt if op < 27 else z.ZeroExt)(32 - width * 8, lane)
            else:
                change = z.Extract(width * 8 - 1, 0, y)
                if lo > 0:
                    change = z.Concat(change, z.Extract(lo - 1, 0, old))
                if hi < 31:
                    change = z.Concat(z.Extract(31, hi + 1, old), change)
            update = z.If((addr & 3) == off, change, update)
        if op < 30:
            mem = z.If(z.And(good, D != 0), z.Store(M, D, update), M)
        else:
            mem = z.If(good, z.Store(M, idx, update), M)
        nextpc = z.If(good, nextpc, lit(0))
    elif op != 33:
        raise ValueError(op)
    if dst is not None:
        mem = z.If(D == 0, M, z.Store(M, D, dst))
    return z.Store(mem, 32, nextpc)


def obligation(body, op, imm):
    e = Executor(D | (A << 5) | (B << 10) | (op << 15) | (int(imm) << 21), K)
    e.cmd(body)
    s = z.SolverFor("QF_AUFBV")
    s.set(timeout=90000)
    s.add(z.ULT(A, 32), z.ULT(B, 32), z.ULT(D, 32), M[0] == 0, z.ULT(I, 131105))
    if 19 <= op <= 24 or op >= 30:
        s.add(D == 0)
    s.add(z.simplify(z.Or(*e.bad, e.state[I] != spec(op, imm)[I])))
    return s


FORMS = [(o, False) for o in range(34) if o != 15] + [
    (o, True) for o in (0, 2, 3, 4, 5, 6, 7, 8, 9)
]
if __name__ == "__main__":
    body = lift((HERE / "Step.rt").read_bytes())["body"]
    for op, imm in FORMS:
        s = obligation(body, op, imm)
        result = s.check()
        print(op, imm, result, flush=True)
        if result != z.unsat:
            raise ValueError(s.model() if result == z.sat else s.reason_unknown())
