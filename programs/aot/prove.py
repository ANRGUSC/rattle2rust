"""Check each lifted operation against independent ISA equations, including traps."""

import sys

from emit import FORMS, name
from run import IMAGE, ops

sys.path[:0] = [str(IMAGE), str(IMAGE.parent)]
import lift
from symbolic import A, B, D, I, K, M, Executor, spec, z


def bodies(source):
    root = lift.parser.parse(source.encode()).root_node
    if root.has_error:
        raise ValueError("syntax")
    result = {}
    for fn in root.named_children:
        label = lift.text(lift.field(fn, "name"))
        params = lift.text(lift.field(fn, "parameters"))
        if (
            params != "(s: &mut [u32], d: u32, a: u32, b: u32, k: u32)"
            or label in result
        ):
            raise ValueError(label)
        lift.env = {"d": 0, "a": 1, "b": 2, "k": 3}
        lift.helpers = {}
        lift.slots = 4
        result[label] = lift.cmd(lift.field(fn, "body"))
    if set(result) != {name(*x) for x in FORMS}:
        raise ValueError("missing operation")
    return result


def solver(body, op, imm):
    e = Executor(D, A)
    e.reg.update({2: B, 3: K})
    e.cmd(body)
    s = z.SolverFor("QF_AUFBV")
    s.set(timeout=90000)
    s.add(M[0] == 0, z.ULT(I, 131105))
    if 19 <= op <= 24 or op >= 30:
        s.add(D == 0)
    s.add(z.simplify(z.Or(*e.bad, e.state[I] != spec(op, imm)[I])))
    return s


def check():
    source = ops()
    table = bodies(source)
    for op, imm in FORMS:
        label = name(op, imm)
        s = solver(table[label], op, imm)
        result = s.check()
        print(label, result, flush=True)
        if result != z.unsat:
            raise ValueError(s.model() if result == z.sat else s.reason_unknown())
    # Corrupt the fall-through PC or link register, without touching the reference.
    for op, imm in FORMS:
        label = name(op, imm)
        bad = source.replace("pc.wrapping_add(4)", "pc.wrapping_add(8)")
        s = solver(bodies(bad)[label], op, imm)
        if s.check() != z.sat:
            raise ValueError(("mutant escaped", label))
    print("rejected", len(FORMS), "mutated operations")


if __name__ == "__main__":
    check()
