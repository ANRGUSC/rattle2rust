"""Translation validation of the linked RV32IM and RV32IMC binaries at every guest PC.

Symbolically execute the linked program function, including its dispatcher,
helpers and bounds checks. No summary calls into Rattle or the compiler.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import json
import sys
import struct
from elftools.elf.elffile import ELFFile
from run import IMAGE, OUT, sha, inputs
from compressed import expand

sys.path.insert(0, str(IMAGE))
from symbolic import A, B, D, K, M, I, spec, z, lit, quo, remu

MASK = 0xFFFFFFFF
BASE = 0x100000
WORDS = 131105
STACK = 0x300000
SAVED = (2, 3, 4, 8, 9, *range(18, 28))


def load(file, compressed):
    alignment = 2 if compressed else 4
    with file.open("rb") as f:
        elf = ELFFile(f)
        sec = elf.get_section_by_name(".text")
        if (
            elf["e_machine"] != "EM_RISCV"
            or elf.elfclass != 32
            or not elf.little_endian
            or not (sec["sh_flags"] & 4)
            or sec["sh_addr"] + sec.data_size > BASE
        ):
            raise ValueError("invalid text segment")
        code = {}
        data = sec.data()
        spans = [
            p
            for p in elf.iter_segments()
            if p["p_type"] == "PT_LOAD"
            and p["p_flags"] & 1
            and p["p_vaddr"] <= sec["sh_addr"]
            and sec["sh_addr"] + len(data) <= p["p_vaddr"] + p["p_filesz"]
        ]
        (segment,) = spans
        j = sec["sh_addr"] - segment["p_vaddr"]
        if segment.data()[j : j + len(data)] != data:
            raise ValueError("ELF executable bytes differ")
        starts = []
        for sym in elf.get_section_by_name(".symtab").iter_symbols():
            if (
                not sym.name.startswith("_ZN7program")
                or sym["st_info"]["type"] != "STT_FUNC"
            ):
                continue
            pc = sym["st_value"]
            if sym.name.startswith("_ZN7program7program17h"):
                starts.append(pc)
            offset = pc - sec["sh_addr"]
            if (
                offset < 0
                or pc % alignment
                or sym["st_size"] % alignment
                or offset + sym["st_size"] > len(data)
            ):
                raise ValueError("bad symbol extent")
            k = 0
            while k < sym["st_size"]:
                half = struct.unpack_from("<H", data, offset + k)[0]
                length = 4 if half & 3 == 3 else 2
                if length < alignment or k + length > sym["st_size"]:
                    raise ValueError("instruction width")
                word = (
                    expand(half)
                    if length == 2
                    else struct.unpack_from("<I", data, offset + k)[0]
                )
                code[pc + k] = (word, length)
                k += length
        (start,) = starts
        return start, code, sha(struct.pack("<I", sec["sh_addr"]) + data)


def sx(x, n=32):
    return x - (1 << n) if x >> (n - 1) else x


def norm(x):
    if isinstance(x, int):
        return x & MASK
    v = z.simplify(x)
    return v.as_long() if z.is_bv_value(v) else v


def bv(x):
    return lit(x) if isinstance(x, int) else x


def predicate(f, a, b):
    if f == 0:
        return a == b
    if f == 1:
        return a != b
    if f not in (4, 5, 6, 7):
        raise ValueError("reserved branch")
    if isinstance(a, int) and isinstance(b, int):
        if f < 6:
            a, b = sx(a), sx(b)
        return a < b if f % 2 == 0 else a >= b
    if f == 4:
        return bv(a) < bv(b)
    if f == 5:
        return bv(a) >= bv(b)
    if f == 6:
        return z.ULT(a, b)
    return z.UGE(a, b)


def alu(f, g, a, b):
    if g == 1:
        if f == 0:
            return a * b
        if f < 4:
            raise ValueError("unsupported multiply high")
        x, y = bv(a), bv(b)
        if f in (5, 7):
            # Shared arbitrary nonzero quotient and remainder include actual RV32 values.
            return (
                z.If(y == 0, lit(-1), quo(x, y))
                if f == 5
                else z.If(y == 0, x, remu(x, y))
            )
        # Truncate toward zero, including INT_MIN / -1 and zero divisors.
        u, v = z.If(x < 0, -x, x), z.If(y < 0, -y, y)
        if f == 4:
            q = quo(u, v)
            return z.If(y == 0, lit(-1), z.If((x ^ y) < 0, -q, q))
        r = remu(u, v)
        return z.If(y == 0, x, z.If(x < 0, -r, r))
    if g == 32 and f == 0:
        return a - b
    if g == 32 and f == 5:
        return bv(a) >> (b & 31)
    if g != 0:
        raise ValueError(("unsupported alu", f, g))
    if f == 0:
        return a + b
    if f == 1:
        return a << (b & 31)
    if f in (2, 3):
        test = predicate(4 if f == 2 else 6, a, b)
        return int(test) if isinstance(test, bool) else z.If(test, lit(1), lit(0))
    if f == 4:
        return a ^ b
    if f == 5:
        return (
            a >> (b & 31)
            if isinstance(a, int) and isinstance(b, int)
            else z.LShR(a, b & 31)
        )
    if f == 6:
        return a | b
    if f == 7:
        return a & b
    raise ValueError("alu")


@lru_cache(None)
def semantics(op, imm):
    return spec(op, imm)


def expected(e, k, pc):
    expr = semantics((e >> 15) & 63, bool(e >> 21))
    v = z.substitute(
        expr,
        (A, lit((e >> 5) & 31)),
        (B, lit((e >> 10) & 31)),
        (D, lit(e & 31)),
        (K, lit(k)),
    )
    return z.simplify(z.substitute(z.simplify(v), (M[32], lit(pc)), (M[0], lit(0))))


def sat(condition):
    q = z.simplify(condition)
    if z.is_false(q):
        return False
    if z.is_true(q):
        return True
    s = z.SolverFor("QF_AUFBV")
    s.set(timeout=30000)
    s.add(q)
    ans = s.check()
    if ans == z.unknown:
        raise ValueError(s.reason_unknown())
    return ans == z.sat


REGS = [z.BitVec(f"entry{i}", 32) for i in range(32)]
REGS[:3] = [0, REGS[1] & ~1, STACK]
REGS[10:12] = [BASE, WORDS]


def execute(code, start, guest, want):
    """Both arms of symbolic branches are retained. A feasible escape is a failure."""
    init = REGS.copy()
    work = [(start, init, M, {}, z.BoolVal(True), 0)]
    bad = []
    paths = longest = 0
    while work:
        pc, r, mem, stack, guard, n = work.pop()
        while pc is not None:
            if n >= 512 or pc not in code:
                # Includes panic, unresolved calls and nontermination past the bound.
                bad.append(guard)
                break
            n += 1
            w, length = code[pc]
            opcode = w & 127
            rd = (w >> 7) & 31
            f = (w >> 12) & 7
            a, b = r[(w >> 15) & 31], r[(w >> 20) & 31]
            imm = sx(w >> 20, 12)
            val = None
            nxt = pc + length
            if opcode == 55:
                val = w & ~4095
            elif opcode == 23:
                val = pc + (w & ~4095)
            elif opcode == 19:
                shift = f in (1, 5)
                g = w >> 25 if shift else 0
                if g and not (g == 32 and f == 5):
                    raise ValueError("shift encoding")
                val = alu(f, g, a, (imm & 31) if shift else imm & MASK)
            elif opcode == 51:
                val = alu(f, w >> 25, a, b)
            elif opcode == 111:
                dest = (
                    ((w >> 31) << 20)
                    | (w & 0xFF000)
                    | (((w >> 20) & 1) << 11)
                    | (((w >> 21) & 1023) << 1)
                )
                val, nxt = nxt, pc + sx(dest, 21)
            elif w == 0x8067 and z.eq(bv(a), REGS[1]):
                # Only a canonical return to the caller ends a step.
                nxt = None
            elif opcode == 103 and f == 0:
                dest = norm(a + imm)
                if not isinstance(dest, int):
                    raise ValueError("indirect target")
                val, nxt = nxt, dest & ~1
            elif opcode == 99:
                disp = (
                    ((w >> 31) << 12)
                    | (((w >> 7) & 1) << 11)
                    | (((w >> 25) & 63) << 5)
                    | (((w >> 8) & 15) << 1)
                )
                target = pc + sx(disp, 13)
                test = predicate(f, a, b)
                if isinstance(test, bool):
                    if test:
                        nxt = target
                else:
                    take = z.simplify(z.And(guard, test))
                    if not z.is_false(take):
                        work.append((target, r.copy(), mem, stack.copy(), take, n))
                    guard = z.simplify(z.And(guard, z.Not(test)))
                    if z.is_false(guard):
                        break
            elif opcode == 3 or opcode == 35:
                store = opcode == 35
                if (store and f != 2) or f not in (2, 4, 5):
                    raise ValueError("width")
                width = {2: 4, 4: 1, 5: 2}[f]
                addr = norm(a + (sx(((w >> 25) << 5) | rd, 12) if store else imm))
                concrete = isinstance(addr, int)
                if (
                    concrete
                    and STACK - 4096 <= addr < STACK
                    and width == 4
                    and addr % 4 == 0
                ):
                    if store:
                        stack[addr] = b
                    else:
                        val = stack[addr]
                else:
                    if concrete:
                        if not BASE <= addr <= BASE + 4 * WORDS - width or addr % width:
                            bad.append(guard)
                            break
                        j = (addr - BASE) // 4
                    else:
                        bad.append(
                            z.And(
                                guard,
                                z.Or(
                                    z.ULT(addr, BASE),
                                    z.UGT(addr, BASE + 4 * WORDS - width),
                                    addr & (width - 1) != 0,
                                ),
                            )
                        )
                        j = z.LShR(addr - BASE, 2)
                    if store:
                        mem = z.Store(mem, j, bv(b))
                    else:
                        if mem is M and concrete and j in (0, 32):
                            val = guest if j else 0
                        else:
                            val = mem[j]
                        if width != 4:
                            val = z.LShR(bv(val), (addr & 3) * 8) & (
                                (1 << (8 * width)) - 1
                            )
            else:
                raise ValueError((hex(pc), hex(w)))
            if rd and val is not None:
                r[rd] = norm(val)
            pc = None if nxt is None else nxt & MASK
        else:
            paths += 1
            longest = max(longest, n)
            if paths > 128:
                raise ValueError("too many paths")
            for j in SAVED:
                if r[j] is not REGS[j]:
                    bad.append(z.And(guard, bv(r[j]) != bv(REGS[j])))
            if not z.eq(z.simplify(mem), want):
                bad.append(z.And(guard, mem[I] != want[I]))
    if not paths:
        return False, paths, longest
    mismatch = z.Or(*bad)
    if bad and sat(z.And(M[0] == 0, M[32] == guest, z.ULT(I, WORDS), mismatch)):
        return False, paths, longest
    return True, paths, longest


def validate(record, target="rv32im"):
    i = record["index"]
    rows, _, _, _, info = inputs(i)
    elf = OUT / f"{i:03}" / target
    if sha(elf.read_bytes()) != record[target + "_sha256"]:
        raise ValueError("ELF changed")
    start, code, digest = load(elf, target == "rv32imc")
    paths = longest = 0
    for j, (word, e, k) in enumerate(rows):
        pc = 65536 + 4 * j
        out = expected(e, k, pc)
        try:
            ok, p, n = execute(code, start, pc, out)
        except Exception as exc:
            raise RuntimeError((i, j, hex(word))) from exc
        if not ok:
            raise ValueError(("difference", i, j, hex(word), hex(e), k))
        longest = max(longest, n)
        paths += p
    # Replace the actual first machine instruction with a return.
    corrupt = code.copy()
    corrupt[start] = (0x8067, code[start][1])
    if execute(corrupt, start, 65536, expected(*rows[0][1:], 65536))[0]:
        raise ValueError("mutation escaped")
    print(i, len(rows), paths, longest, flush=True)
    return dict(
        index=i,
        text_sha256=digest,
        words=len(rows),
        paths=paths,
        max_steps=longest,
        mutation_rejected=True,
        **(
            {"compressed": sum(size == 2 for _, size in code.values())}
            if target == "rv32imc"
            else {}
        ),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("split", choices=["dev", "held"])
    p.add_argument("--jobs", type=int, default=7)
    p.add_argument("--target", choices=["rv32im", "rv32imc"], default="rv32im")
    p.add_argument("--indices", type=int, nargs="+")
    args = p.parse_args()
    rows = json.loads((OUT / (args.split + ".json")).read_bytes())
    if args.indices:
        rows = [r for r in rows if r["index"] in args.indices]
    with ProcessPoolExecutor(args.jobs) as pool:
        result = list(pool.map(validate, rows, [args.target] * len(rows)))
    if not args.indices:
        suffix = "-machine.json" if args.target == "rv32im" else "-compressed.json"
        (OUT / (args.split + suffix)).write_text(json.dumps(result, indent=2) + "\n")
