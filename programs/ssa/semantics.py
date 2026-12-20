"""Independent symbolic evaluation of typed LLVM operations and emitted Rattle.

The semantics factors out the shared bit-level service ABI. Each recorded action
receives a new, unconstrained result. Forwarding, upper bits and ordering matter.
"""

import struct, re
import z3 as z
from tree_sitter import Language, Parser
import tree_sitter_rust
import ir as L

parser = Parser(Language(tree_sitter_rust.language()))


def b(n, w=64):
    return z.BitVecVal(n, w)


def fit(x, w=64):
    if isinstance(x, int):
        return b(x, w)
    k = x.size()
    if w < k:
        return z.Extract(w - 1, 0, x)
    if w == k:
        return x
    return z.ZeroExt(w - k, x)


def sfit(x, w):
    return z.SignExt(w - x.size(), x)


def read_int(x):
    return z.simplify(x).as_long()


def sym(addr):
    return z.BitVec(f"addr{addr}", 32)


def need(valid, why):
    if not valid:
        raise ValueError(why)


def text(t):
    return t.text.decode()


def get(t, k):
    return t.child_by_field_name(k)


def strip(t):
    while t.type in (
        "expression_statement",
        "parenthesized_expression",
        "else_clause",
    ) or (t.type == "block" and len(t.named_children) == 1):
        (t,) = t.named_children
    return t


class Actions:
    def __init__(self):
        self.trace = []
        self.valid = []

    def effect(self, label, *args):
        self.trace.append((label, *args))
        return z.BitVec(
            "reply" + str(len(self.trace)), 64 if label == "function" else 32
        )

    def io(self, kind, x=0, y=0):
        return self.effect(kind, fit(x, 32), fit(y, 32))

    def choose(self, condition, yes, no):
        self.trace.append(("when", condition))
        a = yes()
        self.trace.append(("else",))
        d = no()
        self.trace.append(("end",))
        return z.If(condition, a, d)


class Rattle(Actions):
    """Parse the actual port. Infer the width of unsuffixed integer literals."""

    def __init__(self, env):
        super().__init__()
        self.env = env.copy()

    def value(self, t):
        t = strip(t)
        k = t.type
        if k == "identifier":
            return self.env[text(t)]
        if k == "integer_literal":
            m = re.fullmatch(r"(\d+)(u32|u64)?", text(t))
            if not m:
                raise ValueError(text(t))
            return b(int(m[1]), 32 if m[2] == "u32" else 64)
        if k == "type_cast_expression":
            n = text(get(t, "type"))
            need(n in ("i64", "u32", "u64"), n)
            return fit(self.value(get(t, "value")), int(n[1:]))
        if k == "if_expression":
            cond = self.value(get(t, "condition"))
            left = get(t, "consequence")
            right = get(t, "alternative")
            if text(left).lstrip("{ ").startswith("fun"):
                return self.choose(
                    cond, lambda: self.value(left), lambda: self.value(right)
                )
            n = len(self.trace)
            a = self.value(left)
            d = self.value(right)
            need(n == len(self.trace), "effect in pure select")
            return z.If(cond, a, d)
        if k == "call_expression":
            f = get(t, "function")
            args = get(t, "arguments").named_children
            if f.type == "field_expression":
                x = self.value(get(f, "value"))
                y = self.value(args[0])
                need(len(args) == 1 and x.size() == y.size() == 64, "wrapping operands")
                op = text(get(f, "field"))
                return {
                    "wrapping_add": lambda: x + y,
                    "wrapping_sub": lambda: x - y,
                    "wrapping_mul": lambda: x * y,
                }[op]()
            if text(f) == "io":
                kind, x, y = map(self.value, args)
                j = read_int(kind)
                if j == 1:
                    need(read_int(y) == 0, "address request")
                    return sym(read_int(x))
                return self.io(j, x, y)
            need(
                text(f).startswith("fun") and text(args[0]) == "io", "unknown function"
            )
            return self.effect(
                "function", int(text(f)[3:]), *[self.value(a) for a in args[1:]]
            )
        if k == "binary_expression":
            a = get(t, "left")
            d = get(t, "right")
            op = text(get(t, "operator"))
            x = self.value(a)
            y = self.value(d)
            signed = text(strip(a)).endswith("as i64")
            if x.size() != y.size():
                if d.type == "integer_literal":
                    y = fit(y, x.size())
                elif a.type == "integer_literal":
                    x = fit(x, y.size())
                else:
                    raise ValueError(("width", text(t)))
            if op in ("+", "*"):
                if x.size() == 64:
                    if op == "*":
                        need(read_int(x) * read_int(y) < 2**64, "constant overflow")
                        return x * y
                    raise ValueError("unhandled u64 addition")
                need(x.size() == 32 and not signed, "checked pointer arithmetic")
                full = fit(x) + fit(y) if op == "+" else fit(x) * fit(y)
                self.valid.append(z.ULT(full, b(2**32)))
            if op in ("/", "%"):
                self.valid.append(y != 0)
            if op in ("<<", ">>"):
                self.valid.append(z.ULT(y, x.size()))
            return {
                "==": lambda: x == y,
                "!=": lambda: x != y,
                "<": lambda: x < y if signed else z.ULT(x, y),
                "<=": lambda: x <= y if signed else z.ULE(x, y),
                ">": lambda: x > y if signed else z.UGT(x, y),
                ">=": lambda: x >= y if signed else z.UGE(x, y),
                "+": lambda: x + y,
                "-": lambda: x - y,
                "*": lambda: x * y,
                "&": lambda: x & y,
                "|": lambda: x | y,
                "^": lambda: x ^ y,
                "<<": lambda: x << y,
                ">>": lambda: x >> y if signed else z.LShR(x, y),
                "%": lambda: z.SRem(x, y) if signed else z.URem(x, y),
                "/": lambda: x / y if signed else z.UDiv(x, y),
            }[op]()
        raise ValueError((k, text(t)[:150]))


class Source(Actions):
    """Each LLVM operation works at the width of its own source type."""

    def __init__(self, ctx):
        super().__init__()
        self.ctx = ctx

    def val(self, v):
        k = L.kind(v)
        w = L.bits(L.ty(v))
        if k in (0, 24):
            return fit(self.ctx.env[self.ctx.ids[v]], w)
        if k == 18:
            return b(L.constant(v), w)
        if k == 20:
            return b(0, 32)
        if k == 19:
            x = L.get_fp(v, L.byref(L.I()))
            return b(
                int.from_bytes(struct.pack({32: "<f", 64: "<d"}[w], x), "little"), w
            )
        if k in (5, 8):
            return sym(self.ctx.syms[L.name(v)])
        if k == 10:
            if L.const_op(v) == 29:
                return self.address(v)
            if L.const_op(v) in (39, 40, 41):
                return fit(self.val(L.op(v, 0)), w)
        raise ValueError(("unhandled value", L.show(v)[:100]))

    def address(self, v):
        t = L.gep_ty(v)
        base, *indices = L.args(v)
        x = self.val(base)
        for j, arg in enumerate(indices):
            index = self.val(arg)
            if j > 0 and L.tk(t) == 10:
                field = read_int(index)
                x += L.offset(self.ctx.dl, t, field)
                t = L.element(t, field)
            else:
                if j:
                    t = L.elem(t)
                idx = sfit(index, 32) if index.size() < 32 else fit(index, 32)
                x += idx * L.size(self.ctx.dl, t)
        return x

    def stage(self, args, nfixed):
        j = 0
        for i, a in enumerate(args):
            if i >= nfixed and a.size() > 32 and j % 2:
                self.io(6, j, 0)
                j += 1
            for bit in range(0, a.size(), 32):
                self.io(6, j, z.Extract(min(a.size() - 1, bit + 31), bit, a))
                j += 1
        return j

    def ret(self, result, w):
        if not w:
            return None
        if w == 64:
            return z.Concat(self.io(5), result)
        return fit(result, w)

    def invoke(self, v, w):
        dest = L.callee(v)
        name = L.name(dest)
        if name.startswith(
            ("llvm.lifetime.", "llvm.assume", "llvm.experimental.noalias.")
        ):
            return None
        args = [self.val(L.op(v, i)) for i in range(L.argc(v))]
        c = self.ctx
        if name in c.defs:
            a = self.effect("function", c.syms[name], *[fit(x) for x in args])
            return fit(a, w) if w else None
        if name.startswith("llvm."):
            name = name.split(".")[1]
            if name == "stacksave":
                return self.io(3)
            if name == "stackrestore":
                self.io(4, args[0])
                return None
            if name in ("umin", "umax"):
                a, d = args
                return z.If(z.ULE(a, d) if name == "umin" else z.UGE(a, d), a, d)
            if name == "fshl":
                x, y, s = args
                return z.Extract(
                    2 * w - 1, w, z.Concat(x, y) << fit(z.URem(s, w), 2 * w)
                )
        if name in ("memcpy", "memmove", "memset", "strlen"):
            k = ["memcpy", "memmove", "memset", "strlen"].index(name)
            self.stage([fit(a, 32) for a in args[: 1 if k == 3 else 3]], 3)
            r = self.io(20, k)
            return r if w else None
        if name:
            need(dest in c.imports, ("unresolved", name))
            n = self.stage(args, len(list(L.params(dest))))
            return self.ret(self.io(7, c.syms[name], n), w)
        address = self.val(dest)
        n = self.stage(args, len(args))

        def dispatch(candidates):
            if not candidates:
                res = self.io(21, address, n)
                if w == 64:
                    return z.Concat(self.io(5), res)
                return fit(res)
            k = candidates[-1]
            return self.choose(
                address == sym(c.syms[k]),
                lambda: self.effect("function", c.syms[k], *[fit(x) for x in args]),
                lambda: dispatch(candidates[:-1]),
            )

        options = [k for k, arity in c.defs.items() if arity == len(args)]
        result = dispatch(options)
        return fit(result, w) if w else None

    def eval(self, v):
        k = L.opcode(v)
        n = L.bits(L.ty(v))
        if k in ("call", "invoke"):
            return self.invoke(v, n)
        if k == "gep":
            return self.address(v)
        if k == "fence":
            return None
        if k in ("landingpad", "resume", "unreachable"):
            self.io(99, 1)
            return b(0) if n else None
        vals = [self.val(a) for a in L.args(v)]
        x = vals[0]
        w = x.size()
        y = vals[1] if len(vals) > 1 else None
        if k == "alloca":
            required = fit(x) * L.size(self.ctx.dl, L.alloc_ty(v))
            self.valid.append(z.ULT(required, b(2**32)))
            return self.io(2, required, L.get_align(v) or 1)
        if k == "load":
            lo = self.io(8, x, min(4, (n + 7) // 8))
            if n <= 32:
                return fit(lo, n)
            self.valid.append(z.ULE(x, 0xFFFFFFFB))
            return z.Concat(self.io(8, x + 4, 4), lo)
        if k == "store":
            self.io(10 + min(4, (w + 7) // 8), y, x)
            if w > 32:
                self.valid.append(z.ULE(y, 0xFFFFFFFB))
                self.io(14, y + 4, z.Extract(63, 32, x))
            return None
        if k in ("trunc", "ptrtoint", "inttoptr", "zext", "bitcast", "freeze"):
            return fit(x, n)
        if k == "sext":
            return sfit(x, n)
        if k == "select":
            return z.If(x == 1, y, vals[2])
        if k == "extractvalue":
            a = L.get_index(v)[0] * n
            return z.Extract(a + n - 1, a, x)
        if k == "extractelement":
            off = read_int(y) * n
            return z.Extract(off + n - 1, off, x)
        if k == "icmp":
            cond = {
                32: lambda: x == y,
                33: lambda: x != y,
                34: lambda: z.UGT(x, y),
                35: lambda: z.UGE(x, y),
                36: lambda: z.ULT(x, y),
                37: lambda: z.ULE(x, y),
                38: lambda: x > y,
                39: lambda: x >= y,
                40: lambda: x < y,
                41: lambda: x <= y,
            }[L.pred(v)]()
            return z.If(cond, b(1, 1), b(0, 1))
        fp = (
            "uitofp",
            "sitofp",
            "fptoui",
            "fptosi",
            "fmul",
            "fdiv",
            "fsub",
            "fadd",
            "fpext",
        )
        if k in fp:
            self.stage(vals, len(vals))
            return self.ret(self.io(22, fp.index(k), 256 * w + n), n)
        if k in ("shl", "lshr", "ashr"):
            self.valid.append(z.ULT(y, w))
        if k in ("udiv", "urem", "sdiv", "srem"):
            self.valid.append(y != 0)
        if k in ("sdiv", "srem"):
            self.valid.append(z.Or(x != 1 << (w - 1), y != -1))
        return {
            "add": lambda: x + y,
            "sub": lambda: x - y,
            "mul": lambda: x * y,
            "and": lambda: x & y,
            "or": lambda: x | y,
            "xor": lambda: x ^ y,
            "shl": lambda: x << y,
            "lshr": lambda: z.LShR(x, y),
            "ashr": lambda: x >> y,
            "sdiv": lambda: x / y,
            "srem": lambda: z.SRem(x, y),
            "udiv": lambda: z.UDiv(x, y),
            "urem": lambda: z.URem(x, y),
        }[k]()
