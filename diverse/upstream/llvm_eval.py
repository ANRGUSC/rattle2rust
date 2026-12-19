"""Guarded bit-vector semantics for pure optimized integer LLVM functions."""

import re
import z3 as z
from r2r.front import demand


def bv(v, w=32):
    return z.BitVecVal(v, w)


def pred(p):
    return z.If(p, bv(1, 1), bv(0, 1))


def intrinsic(name, x, y):
    op = name.split(".")[1]
    if op == "bswap":
        return z.Concat(*[z.Extract(i + 7, i, x) for i in range(0, x.size(), 8)])
    if op == "scmp":
        n = int(name.split(".")[2][1:])
        return z.If(x < y, bv(-1, n), z.If(x == y, bv(0, n), bv(1, n)))
    if op in ("umin", "umax", "smin", "smax"):
        return z.If(
            dict(umin=z.ULT(x, y), umax=z.UGT(x, y), smin=x < y, smax=x > y)[op], x, y
        )
    if op == "abs":
        return z.If(x < 0, -x, x)
    if op == "ctpop":
        return sum(z.ZeroExt(x.size() - 1, z.Extract(i, i, x)) for i in range(x.size()))
    if op == "usub" and ".sat." in name:
        return z.If(z.ULT(x, y), 0, x - y)
    if op in ("sadd", "ssub") and ".sat." in name:
        n = x.size()
        t = z.SignExt(1, x) + (z.SignExt(1, y) if op == "sadd" else -z.SignExt(1, y))
        h = 1 << (n - 1)
        return z.Extract(n - 1, 0, z.If(t >= h, h - 1, z.If(t < -h, -h, t)))
    raise ValueError(name)


def operation(i, args, name):
    op = i.opcode
    text = str(i).split(" = ")[-1]
    flags = text.split()
    x = args[0]
    y = args[1] if len(args) > 1 else None
    w = x.size()
    n = i.type.type_width
    ok = []
    if op == "icmp":
        cond = dict(
            eq=x == y,
            ne=x != y,
            ult=z.ULT(x, y),
            ule=z.ULE(x, y),
            ugt=z.UGT(x, y),
            uge=z.UGE(x, y),
            slt=x < y,
            sle=x <= y,
            sgt=x > y,
            sge=x >= y,
        )
        if "samesign" in flags:
            ok.append((x < 0) == (y < 0))
        v = pred(cond[flags[1] if flags[1] != "samesign" else flags[2]])
    elif op == "call":
        demand(name.startswith("llvm."), name)
        if name.startswith("llvm.abs."):
            ok.append(z.Or(y == 0, x != 1 << (w - 1)))
        v = intrinsic(name, x, y)
    elif op in ("trunc", "sext", "zext"):
        if "nneg" in flags:
            ok.append(x >= 0)
        v = {
            "trunc": lambda: z.Extract(n - 1, 0, x),
            "sext": lambda: z.SignExt(n - w, x),
            "zext": lambda: z.ZeroExt(n - w, x),
        }[op]()
        if "nsw" in flags:
            ok.append(z.SignExt(w - n, v) == x)
        if "nuw" in flags:
            ok.append(z.ZeroExt(w - n, v) == x)
    elif op == "freeze":
        v = x
    else:

        def calc(a, b):
            return {
                "add": lambda: a + b,
                "sub": lambda: a - b,
                "mul": lambda: a * b,
                "and": lambda: a & b,
                "or": lambda: a | b,
                "xor": lambda: a ^ b,
                "shl": lambda: a << b,
                "lshr": lambda: z.LShR(a, b),
                "ashr": lambda: a >> b,
                "udiv": lambda: z.UDiv(a, b),
                "sdiv": lambda: a / b,
                "urem": lambda: z.URem(a, b),
            }[op]()

        v = calc(x, y)
        if op in ("shl", "ashr", "lshr"):
            ok.append(z.ULT(y, w))
            if "exact" in flags:
                ok.append(v << y == x)
        if op in ("sdiv", "udiv", "urem"):
            ok.append(y != 0)
            if op == "sdiv":
                ok.append(z.Or(x != 1 << (w - 1), y != -1))
            if "exact" in flags:
                ok.append(v * y == x)
        if "disjoint" in flags:
            ok.append(x & y == 0)
        for flag, ext in [("nsw", z.SignExt), ("nuw", z.ZeroExt)]:
            if flag in flags and op == "mul":
                ok.append(z.BVMulNoOverflow(x, y, flag == "nsw"))
                if flag == "nsw":
                    ok.append(z.BVMulNoUnderflow(x, y))
                continue
            if flag in flags:
                ok.append(ext(w, v) == calc(ext(w, x), ext(w, y)))
    demand(v.size() == n, text)
    return v, z.And(*ok)


def execute(f, inputs):
    blocks = {b: list(b.instructions) for b in f.blocks}
    initial = {
        p: (v, z.BoolVal(True)) for p, v in zip(f.arguments, inputs, strict=True)
    }

    def walk(b, env, previous=None, seen=()):
        demand(b not in seen, "loop")
        env = env.copy()

        def val(a):
            if a in env:
                return env[a]
            demand(a.value_kind.name == "constant_int", str(a)[:120])
            return bv(a.get_constant_value(), a.type.type_width), z.BoolVal(True)

        def go(dest):
            return walk(dest, env, b, seen + (b,))

        pre = []
        for i in blocks[b]:
            op = i.opcode
            if (
                op == "fence"
                and str(i).strip() == 'fence syncscope("singlethread") acquire'
            ):
                continue
            args = list(i.operands)
            if op == "getelementptr":
                table, zero, index = args
                demand(
                    re.fullmatch(
                        r"@[^ ]+ = private unnamed_addr constant \[4 x i32\] \[i32 \d+, i32 \d+, i32 \d+, i32 \d+\], align 4",
                        str(table),
                    )
                    and zero.get_constant_value() == 0
                    and "[4 x i32]" in str(i),
                    "unknown table",
                )
                vals = [bv(int(a)) for a in re.findall(r"i32 (\d+)", str(table))]
                idx, good = val(index)
                env[i] = ([vals, idx], z.And(good, z.ULT(idx, 4)))
                continue
            if op == "load":
                (vals, idx), good = val(args[0])
                demand(
                    "load i32, ptr " in str(i) and "align 4" in str(i), "unknown load"
                )
                v = vals[0]
                for j in range(1, 4):
                    v = z.If(idx == j, vals[j], v)
                pre.append(good)
                env[i] = v, good
                continue
            if op == "phi":
                env[i] = val(args[list(i.incoming_blocks).index(previous)])
                continue
            if op == "unreachable":
                return bv(0), z.BoolVal(False)
            if op == "ret":
                v, ok = val(args[0])
                return v, z.And(*pre, ok)
            if op in ("select", "br"):
                if len(args) == 1:
                    v, ok = go(args[0])
                    return v, z.And(*pre, ok)
                c, valid = val(args[0])
                a, ao = go(args[2]) if op == "br" else val(args[1])
                d, do = go(args[1]) if op == "br" else val(args[2])
                pair = z.If(c == 1, a, d), z.And(valid, z.If(c == 1, ao, do))
                if op == "br":
                    return pair[0], z.And(*pre, pair[1])
                env[i] = pair
                continue
            name = args.pop().name if op == "call" else ""
            if op == "call" and not name.startswith("llvm."):
                demand(
                    "panic" in name
                    or "assert_failed" in name
                    or "slice_end_index_len_fail" in name,
                    name,
                )
                return bv(0), z.BoolVal(False)
            values, valids = zip(*(val(a) for a in args))
            if name == "llvm.assume":
                pre.extend([*valids, values[0] == 1])
                continue
            v, ok = operation(i, values, name)
            env[i] = v, z.And(*valids, ok)
            if op in ("freeze", "udiv", "sdiv", "urem"):
                pre.append(env[i][1])
        raise ValueError("missing return")

    return walk(next(iter(blocks)), initial)
