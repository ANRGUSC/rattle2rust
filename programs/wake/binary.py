"""Check every feasible path through the linked RV32IM wakeup functions.

The host intercepts operation and sleep_now at their symbol addresses. The
decoder reads instruction words directly, independently of the image study.
"""

from pathlib import Path
import hashlib
import json
import struct
import subprocess
import z3 as z
from elftools.elf.elffile import ELFFile

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1] / "build/wake"
N, CAUSE, PAD = z.BitVecs("prior cause pad", 32)
SP = 0x80000


def lit(v):
    return z.BitVecVal(v, 32)


def integer(x):
    x = z.simplify(x)
    if not z.is_bv_value(x):
        raise ValueError(f"symbolic address or event tag {x}")
    return x.as_long()


def sat(formula):
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=10000)
    solver.add(z.ULT(N, 2147483647), formula)
    flag = solver.check()
    if flag == z.unknown:
        raise ValueError(solver.reason_unknown())
    return flag == z.sat


def sign(x, n):
    return (x ^ (1 << (n - 1))) - (1 << (n - 1))


def explore(code, sym, rust):
    tag = "rust" if rust else "cpp"
    regs = [z.BitVec(f"{tag}{i}", 32) for i in range(32)]
    regs[:3] = [lit(0), lit(0), lit(SP)]
    if rust:
        regs[10] = N
    start = sym["translated" if rust else "_Z5setupv"]
    mem = {} if rust else {sym["bootCount"]: N}
    todo = [(start, regs.copy(), mem, [], z.BoolVal(True), 0)]
    results = []
    reached = set()
    while todo:
        pc, r, m, log, guard, steps = todo.pop()
        while True:
            if pc == 0 or pc == sym["sleep_now"]:
                if rust != (pc == 0):
                    raise ValueError("wrong termination")
                if rust:
                    if sat(
                        z.And(
                            guard,
                            z.Or(
                                r[2] != SP,
                                *(r[i] != regs[i] for i in (8, 9, *range(18, 28))),
                            ),
                        )
                    ):
                        raise ValueError("callee-save ABI")
                    result = r[10]
                else:
                    result = m[sym["bootCount"]]
                    log = log + [(lit(912), lit(0), lit(0), lit(0))]
                if len(log) != 10:
                    raise ValueError("unexpected trace size")
                results.append(
                    (guard, [result] + [v for row in log for v in row], steps)
                )
                break
            if steps >= 512:
                raise ValueError("nontermination or proof bound exceeded")
            if pc == sym["operation"]:
                number = integer(r[10])
                reply = {901: CAUSE, 903: PAD}.get(number, lit(0))
                log = log + [(*r[10:13], reply)]
                pc = integer(r[1])
                for i in (1, 5, 6, 7, *range(10, 18), *range(28, 32)):
                    r[i] = z.BitVec(f"{tag}_clobber_{len(log)}_{i}", 32)
                r[10] = reply
                continue
            if pc == sym["unexpected"] or pc not in code:
                raise ValueError(f"unresolved PC {pc:#x}")
            reached.add(pc)
            steps += 1
            w = code[pc]
            rd = (w >> 7) & 31
            a = r[(w >> 15) & 31]
            b = r[(w >> 20) & 31]
            imm = sign(w >> 20, 12)
            op = w & 127
            f = (w >> 12) & 7
            nxt = pc + 4
            value = None
            if op == 55:
                value = lit(w & ~4095)
            elif op == 23:
                value = lit(pc + (w & ~4095))
            elif op == 19 and f == 0:
                value = a + imm
            elif op in (3, 35) and f == 2:
                store = op == 35
                offset = sign((w >> 25) * 32 + rd, 12) if store else imm
                addr = integer(a + offset)
                globals_ = [sym["bootCount"], sym.get("touchPin")] if not rust else []
                if addr % 4 or not (addr in globals_ or SP - 2048 <= addr < SP):
                    raise ValueError(("access", addr))
                if store:
                    m[addr] = b
                else:
                    value = m[addr]  # uninitialized loads are errors
            elif op == 103 and f == 0:
                value = lit(pc + 4)
                nxt = integer(a + imm) & ~1
            elif op == 111:
                value = lit(pc + 4)
                disp = (
                    ((w >> 31) << 20)
                    | (w & 0xFF000)
                    | (((w >> 20) & 1) << 11)
                    | (((w >> 21) & 1023) << 1)
                )
                nxt = pc + sign(disp, 21)
            elif op == 99 and f in (0, 1, 6, 7):
                take = {0: a == b, 1: a != b, 6: z.ULT(a, b), 7: z.UGE(a, b)}[f]
                disp = (
                    ((w >> 31) << 12)
                    | (((w >> 7) & 1) << 11)
                    | (((w >> 25) & 63) << 5)
                    | (((w >> 8) & 15) << 1)
                )
                branch = z.And(guard, take)
                if sat(branch):
                    todo.append(
                        (pc + sign(disp, 13), r.copy(), m.copy(), log, branch, steps)
                    )
                guard = z.And(guard, z.Not(take))
                if not sat(guard):
                    break
            else:
                raise ValueError(("unsupported feasible instruction", hex(pc), hex(w)))
            if rd and value is not None:
                r[rd] = z.simplify(value)
            pc = nxt
    if not results or sat(z.Not(z.Or(*(p for p, _, _ in results)))):
        raise ValueError("missing domain")
    return results, reached


def difference(left, right):
    differences = []
    for a, x, _ in left:
        for b, y, _ in right:
            differences.append(
                z.And(a, b, z.Or(*(i != j for i, j in zip(x, y, strict=True))))
            )
    return z.Or(*differences)


def prove(d):
    subprocess.run(["bash", HERE / "build.sh", d], check=True)
    with (d / "wake.elf").open("rb") as stream:
        elf = ELFFile(stream)
        text = elf.get_section_by_name(".text")
        start = text["sh_addr"]
        data = text.data()
        code = {
            start + 4 * i: w for i, (w,) in enumerate(struct.iter_unpack("<I", data))
        }
        sym = {
            s.name: s["st_value"]
            for s in elf.get_section_by_name(".symtab").iter_symbols()
        }
    cpp, cpcs = explore(code, sym, False)
    rust, rpcs = explore(code, sym, True)
    if sat(difference(cpp, rust)):
        raise ValueError("observable difference")
    # Change only the translated delay from 1000 to 1001. Same host and inputs.
    (pc,) = [pc for pc in rpcs if code[pc] == 0x3E800593]
    altered = dict(code)
    altered[pc] ^= 1 << 20
    bad, _ = explore(altered, sym, True)
    if not sat(difference(cpp, bad)):
        raise ValueError("missed binary mutation")
    return dict(
        name=d.name,
        text_sha256=hashlib.sha256(data).hexdigest(),
        cpp_paths=len(cpp),
        rust_paths=len(rust),
        cpp_words=len(cpcs),
        rust_words=len(rpcs),
        longest_path=max(k for _, _, k in cpp + rust),
        difference="unsat",
        changed_delay="sat",
    )


if __name__ == "__main__":
    rows = [prove(OUT / p.stem) for p in sorted(HERE.glob("*.rt"))]
    report = json.dumps(rows, indent=2) + "\n"
    print(report, end="")
    (OUT / "binary.json").write_text(report)
