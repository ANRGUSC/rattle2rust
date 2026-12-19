from images import ARCHS, GROUPS, DATA, OUT, functions, path, demand
import json, sys
from binding import inputs
from binding import bind
from machine import execute
from provenance import frozen
import specifications as specs
from r2r.semantics import symbolic
from concurrent.futures import ProcessPoolExecutor
import z3 as z
import os


def products(t):
    if (
        t.decl().kind() == z.Z3_OP_BMUL
        and t.size() == 32
        and not any(z.is_bv_value(z.simplify(v)) for v in t.children())
    ):
        yield t
    for c in t.children():
        yield from products(c)


def equivalent(a, b):
    # Discharge each operand identity before generalizing shared products.
    def same(x, y):
        if z.eq(x, y):
            return True
        s = z.SolverFor("QF_BV")
        s.set(timeout=120)
        s.add(x != y)
        return s.check() == z.unsat

    left, right = {}, {}
    for p in dict.fromkeys(products(a)):
        x, y = p.children()
        for q in dict.fromkeys(products(b)):
            if q in right:
                continue
            u, v = q.children()
            if (same(x, u) and same(y, v)) or (same(x, v) and same(y, u)):
                left[p] = right[q] = z.FreshConst(p.sort())
                break
    if left:
        eq = z.substitute(a, *left.items()) == z.substitute(b, *right.items())
        if verify(eq) == "unsat":
            return "unsat"
        bounds = [
            c >= -16384 for p, c in left.items() if verify(p >= -16384) == "unsat"
        ]
        if bounds and verify(z.Implies(z.And(*bounds), eq)) == "unsat":
            return "unsat"
    return verify(a == b)


def verify(query):
    s = z.SolverFor("QF_BV")
    s.set(timeout=int(os.getenv("SOLVER_MS", "120000")))
    s.add(z.Not(query))
    status = s.check()
    return str(status) if status != z.sat else str(s.model())


def compare(job):
    group, f, rows = job
    key = f.name[4:]
    xyz = z.BitVecs("x y z", 32)
    guards = []
    actual = symbolic(f.body, dict(zip(f.args, xyz)), guards)
    contract = getattr(specs, group)(key, *xyz)
    result = {
        "id": key,
        "port": (
            equivalent(actual, contract)
            if verify(z.And(*guards)) == "unsat"
            else "safety open"
        ),
    }
    for a in ARCHS:
        row = rows[a]
        demand(len(f.args) <= 3, "unsupported ABI")
        bind(path(group, f, a), row, (OUT / group / (a + ".lean")).read_text())
        machine = execute(row["ops"], xyz[: len(f.args)])
        result[a] = equivalent(machine, actual)
    print(result, flush=True)
    return result


def jobs(groups):
    for group in groups:
        rows = json.loads((OUT / group / "decode.json").read_text())
        for f in functions(group):
            yield group, f, {r["arch"]: r for r in rows if r["id"] == f.name[4:]}


if __name__ == "__main__":
    frozen()
    groups = sys.argv[1:] or GROUPS
    demand(set(groups) <= set(GROUPS), "unknown group")
    with ProcessPoolExecutor(3) as pool:
        results = list(pool.map(compare, jobs(groups)))
    for group in groups:
        keys = {row["id"] for row in DATA if row["category"] == group}
        rows = [r for r in results if r["id"] in keys]
        record = dict(inputs=inputs(group), results=rows)
        (OUT / group / "solver.json").write_text(json.dumps(record, indent=2))
    demand(
        all(r[k] == "unsat" for r in results for k in ("port", *ARCHS)),
        "open obligations",
    )
