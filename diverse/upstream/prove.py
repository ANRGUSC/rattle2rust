from build import HERE, OUT, ROWS, compile_unit, Path, demand, sys, json, hashlib
from llvm_eval import execute
from images import functions
from check import equivalent, verify, symbolic
import llvmlite.binding as llvm
import z3 as z
from concurrent.futures import ProcessPoolExecutor


def domain(k, x, y, t):
    if k == "position":
        return z.Or((x & 65535) != 65535, (y & 65535) != 65535)
    if k == "lookup":
        return (x & 255) != (z.LShR(x, 16) & 255)
    if k == "push":
        return z.UGE(x & 255, z.LShR(x, 8) & 255)
    if k == "pop":
        return z.And(
            z.UGE(x & 255, z.LShR(x, 8) & 255), z.UGE(x & 255, z.LShR(x, 16) & 255)
        )
    if k == "toggle":
        return z.And(z.ULE(y, t), z.ULE(t, 32))
    if k in ("next", "prev"):
        return z.ULT(x, 17)
    if k in ("depth", "slice"):
        return z.And(z.ULT(x, 17), z.ULT(y, 17), z.Or(t == 0, x == y))
    if k in ("occupied", "free"):
        return z.And(z.ULT(x, 64), z.ULT(y, 64), z.ULE((y - x) & 63, 32))
    if k in ("grant", "remaining"):
        return z.And(z.ULE(x, 64), z.ULE(y, 64))
    if k in ("contig", "dequeue"):
        return z.ULE(y, 64)
    if k == "enqueue":
        return z.And(z.ULE(x, 64), z.ULE(y, 64))
    if k == "allocated":
        return z.And(z.ULE(x, 64), z.ULE(y, 64))
    if k == "packet":
        return z.And(
            z.ULE(x, 64), z.ULE(y, x), z.Or(x != 64, y == 64), z.Or(x == 0, y != 0)
        )
    if k == "trim":
        return z.ULE(t, x & 65535)
    if k == "delay":
        return y != 0
    if k == "disinherit":
        return t != 0
    if k == "period":
        return x != 0
    if k == "segment":
        return z.UGE(x & 65535, (y & 15) * 4)
    if k == "servo_angle":
        return z.ULT(x, 544)
    if k == "servo_ticks":
        return x >= 0
    if k == "servo_read":
        return z.And(x >= 544, x <= 2400)
    return z.BoolVal(True)


def prove(job):
    ir, k = job
    try:
        module = llvm.parse_assembly(ir.read_text())
        module.verify()
        f = module.get_function("ref_" + k)
        g = ROWS[k]["category"]
        port = next(p for p in functions(g) if p.name == "app_" + k)
        xyz = z.BitVecs("x y z", 32)
        ref, ok = execute(f, xyz)
        guards = []
        actual = symbolic(port.body, dict(zip(port.args, xyz)), guards)
        d = domain(k, *xyz)
        demand(verify(z.Not(d)) not in ("unsat", "unknown"), "empty domain")
        safe = verify(z.Implies(d, z.And(ok, *guards)))
        match = (
            equivalent(ref, actual)
            if z.is_true(d)
            else verify(z.Implies(d, ref == actual))
        )
        record = dict(
            id=k,
            defined=safe,
            equal=match,
            domain=d.sexpr(),
            ir=hashlib.sha256(str(f).encode()).hexdigest(),
        )
    except Exception as e:
        record = dict(id=k, error=repr(e)[:220])
    print(
        k,
        record.get("defined"),
        record.get("equal"),
        record.get("error", ""),
        flush=True,
    )
    return record


if __name__ == "__main__":
    cache = Path(sys.argv[1])
    units = sys.argv[2:] or sorted(
        p.name for p in HERE.iterdir() if p.suffix in (".cpp", ".rs")
    )
    jobs = []
    sources = {}
    for unit in units:
        ir, used = compile_unit(unit, cache)
        sources[unit] = used
        for k in used:
            if k in ROWS:
                jobs.append((ir, k))
    keys = [k for ir, k in jobs]
    demand(
        len(set(keys)) == len(keys) and (sys.argv[2:] or set(keys) == set(ROWS)),
        "scope",
    )
    with ProcessPoolExecutor(4) as pool:
        results = list(pool.map(prove, jobs))
    (OUT / "results.json").write_text(
        json.dumps(dict(sources=sources, checks=results), indent=2) + "\n"
    )
    demand(all(r.get("defined") == r.get("equal") == "unsat" for r in results), "open")
