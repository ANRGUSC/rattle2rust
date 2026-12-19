"""Bit-vector return expression for the supported acyclic RV32 leaf instructions."""

import z3 as z
from r2r.front import demand


def w(v):
    return z.BitVecVal(v, 32)


def execute(program, inputs):
    index = {row[0]: i for i, row in enumerate(program)}
    demand(program and len(index) == len(program) and program[0][0] == 0, "invalid CFG")

    def visit(i, regs, seen=frozenset()):
        demand(i not in seen, "cycle")
        seen = seen | {i}
        pc, op, *args = program[i]
        if op == "jalr":
            demand(args == [0, 1, 0], "unexpected indirect call")
            return regs[10]
        if op == "jal":
            rd, disp = args
            demand(rd == 0, "unexpected link register")
            return visit(index[pc + disp], regs, seen)
        if op.startswith("b"):
            l, r, disp = args

            x, y = regs[l], regs[r]
            pred = {
                "beq": x == y,
                "bne": x != y,
                "bltu": z.ULT(x, y),
                "bgeu": z.UGE(x, y),
                "blt": x < y,
                "bge": x >= y,
            }[op]
            return z.If(
                pred, visit(index[pc + disp], regs, seen), visit(i + 1, regs, seen)
            )
        rd = args[0]
        demand(rd in range(10, 18), "not an argument/scratch register")
        if op == "lui":
            value = w(args[1] << 12)
        else:
            x = regs[args[1]]
            y = w(args[2]) if op.endswith("i") or op == "sltiu" else regs[args[2]]
            if op in ("slli", "srli", "srai"):
                demand(0 <= args[2] < 32, "invalid immediate")
            value = {
                "add": lambda: x + y,
                "addi": lambda: x + y,
                "sub": lambda: x - y,
                "and": lambda: x & y,
                "andi": lambda: x & y,
                "or": lambda: x | y,
                "xor": lambda: x ^ y,
                "xori": lambda: x ^ y,
                "sll": lambda: x << (y & 31),
                "srl": lambda: z.LShR(x, y & 31),
                "slli": lambda: x << y,
                "srli": lambda: z.LShR(x, y),
                "srai": lambda: x >> y,
                "slt": lambda: z.If(x < y, w(1), w(0)),
                "slti": lambda: z.If(x < y, w(1), w(0)),
                "sltu": lambda: z.If(z.ULT(x, y), w(1), w(0)),
                "sltiu": lambda: z.If(z.ULT(x, y), w(1), w(0)),
                "divu": lambda: z.UDiv(x, y),
                "mul": lambda: x * y,
                "mulhu": lambda: z.Extract(63, 32, z.ZeroExt(32, x) * z.ZeroExt(32, y)),
            }[op]()
        return visit(i + 1, {**regs, rd: value}, seen)

    return visit(0, {0: w(0), **{10 + i: v for i, v in enumerate(inputs)}})
