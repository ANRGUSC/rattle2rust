"""Exact QF_BV equivalence of each acyclic linked step, the Rattle IR and a transition contract."""

import json
import z3 as z
from fields import OUT, HERE, fields
from apps import APPS
from r2r.front import demand, parse
from r2r.semantics import symbolic, formula


def word(v):
    return z.BitVecVal(v, 32)


def execute(program, inputs):
    index = {row[0]: i for i, row in enumerate(program)}

    def walk(i, regs):
        pc, op, *args = program[i]
        if op == "jalr":
            demand(args == [0, 1, 0], "unexpected indirect call")
            return regs[10]
        if op == "jal":
            rd, disp = args
            demand(rd == 0 and disp > 0, "non-forward jump")
            return walk(index[pc + disp], regs)
        if op in ("beq", "bne", "bltu", "bgeu"):
            l, r, disp = args
            demand(disp > 0, "non-forward branch")
            x, y = regs[l], regs[r]
            pred = {
                "beq": x == y,
                "bne": x != y,
                "bltu": z.ULT(x, y),
                "bgeu": z.UGE(x, y),
            }[op]
            return z.If(pred, walk(index[pc + disp], regs), walk(i + 1, regs))
        rd = args[0]
        demand(10 <= rd <= 17, "unexpected register write")
        if op == "lui":
            value = word(args[1] << 12)
        else:
            x = regs[args[1]]
            y = word(args[2]) if op.endswith("i") or op == "sltiu" else regs[args[2]]
            if op in ("slli", "srli"):
                demand(0 <= args[2] < 32, "invalid immediate")
            value = {
                "add": x + y,
                "addi": x + y,
                "sub": x - y,
                "and": x & y,
                "andi": x & y,
                "or": x | y,
                "xor": x ^ y,
                "xori": x ^ y,
                "slli": x << y,
                "srli": z.LShR(x, y),
                "slt": z.If(x < y, word(1), word(0)),
                "sltu": z.If(z.ULT(x, y), word(1), word(0)),
                "sltiu": z.If(z.ULT(x, y), word(1), word(0)),
            }[op]
        return walk(i + 1, {**regs, rd: value})

    return walk(0, {0: word(0), 10: inputs[0], 11: inputs[1], 12: inputs[2]})


def low(x, bits):
    return z.ZeroExt(32 - bits, z.Extract(bits - 1, 0, x))


def cap(x, n):
    return z.If(z.UGT(x, n), word(n), x)


def contract(name, s, v, r):
    if name == "framer":
        active = z.If(s < 0, word(0), s)
        length = cap(z.LShR(active, 8) + 1, 8388607)
        return z.If(low(v, 8) == r, active + 2**31, length * 256 + low(active ^ v, 8))
    if name == "pulses":
        count = cap(z.LShR(s, 24) + 1, 255)
        remain = word(2**24 - 1) - low(s, 24)
        duration = z.If(z.UGT(v, remain), word(2**24 - 1), low(s, 24) + v)
        return z.If(z.ULE(v, r), s, count * 2**24 + duration)
    if name == "fader":
        x = low(s, 10)
        target = cap(v, 1023)
        # Differences fit signed 32 bits.
        distance = target - x
        return x + z.If(distance > r, r, z.If(distance < -r, -r, distance))
    if name == "backlog":
        avg = z.UDiv(low(s, 7) * 3 + r + 2, 4)
        threshold = z.If(z.ULT(v, 2), word(2), cap(v, 127))
        alarm = z.Or(avg >= threshold, z.And((s & 128) != 0, avg * 2 > threshold))
        return avg + z.If(alarm, word(128), word(0))
    demand(name == "watchdog", "unknown app")
    recent = z.Or(r == 0, low(v, 1) == 1)
    old = low(z.LShR(s, 16), 6)
    age = z.If(recent, word(0), cap(low(s, 16) + 1, 65535))
    return age + z.If(old > r, old, r) * 65536 + z.If(age > 7, word(2**31), word(0))


def check():
    from machine import generate

    decoded = generate()
    report = []
    for name, (i, _, _) in APPS.items():
        (f,) = parse((HERE / "apps" / (name + ".rt")).read_text())
        reader, lo, size = list(fields())[i]
        demand(
            all(
                row["reader"] == reader
                for row in json.loads((HERE / "apps.json").read_text())
                if row["app"] == name
            ),
            "reader mismatch",
        )
        s, v, raw = z.BitVecs("state event snapshot", 32)
        r = z.URem(z.UDiv(raw, 2**lo), size)
        inputs = (s, v, r)
        env = dict(zip(f.args, inputs, strict=True))
        conditions = [formula(t, env) for k, _, t in f.clauses if k == "requires"]
        result = symbolic(f.body, env, conditions)
        expected = contract(name, *inputs)
        for arch in ("rv32im", "rv32imc"):
            program = decoded["App_" + name + "_" + arch]
            got = execute(program, inputs)
            solver = z.SolverFor("QF_BV")
            solver.set(timeout=30000)
            solver.add(z.Not(z.And(*conditions, expected == result, got == expected)))
            status = solver.check()
            demand(status == z.unsat, f"{name} {status}")
            # Require a concrete counterexample when the returned word is corrupted.
            solver.reset()
            solver.add((got ^ 1) != expected)
            demand(solver.check() == z.sat, "missing mutant")
            report.append(
                dict(
                    name=name,
                    arch=arch,
                    instructions=len(program),
                    counterexample=str(status),
                    mutant="sat",
                )
            )
            print(name, arch, status, flush=True)
    (OUT / "checks.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    check()
