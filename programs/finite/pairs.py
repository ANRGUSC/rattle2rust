"""Per-event refinement for the ten direct ports under a shared ABI model.

Symbolically execute RV32IM ELF bytes from both entry points. No calls into
the image interpreter. Reject unknown instructions and incomplete exploration.
"""

import hashlib
import json
from pathlib import Path
import struct
from elftools.elf.elffile import ELFFile
import z3 as z

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1] / "build/finite"
STACK = 0x80000
STATE = 0x30000
FLAGS = {
    "TouchButton": ["touchActive", "lastTouchActive", "testingLower"],
    "TouchInterrupt": ["touch1detected", "touch2detected"],
    "TouchButtonV2": ["touch1detected", "touch2detected"],
    "ConsumerControl": ["previousButtonState"],
}
PAIR = ["_Z9gotTouch1v", "_Z9gotTouch2v"]
IRQ = {
    "TouchButton": ["_Z13gotTouchEventv"],
    "TouchInterrupt": PAIR,
    "TouchButtonV2": PAIR,
}


def lit(x):
    return z.BitVecVal(x, 32)


def small(name, n):
    return z.ZeroExt(32 - n, z.BitVec(name, n))


def known(v):
    x = z.simplify(v)
    if not z.is_bv_value(x):
        raise ValueError(f"symbolic address or service: {x}")
    return x.as_long()


def sat(guard):
    if z.is_true(guard) or z.is_false(guard):
        return z.is_true(guard)
    s = z.SolverFor("QF_BV")
    s.set(timeout=10000)
    s.add(guard)
    answer = s.check()
    if answer == z.unknown:
        raise ValueError(s.reason_unknown())
    return answer == z.sat


def sx(v, n):
    return v - (1 << n) if v & (1 << (n - 1)) else v


def put(m, addr, x, width=4):
    for j in range(width):
        m[addr + j] = z.simplify(z.Extract(8 * j + 7, 8 * j, x))


def get(m, addr, width=4):
    if width == 1:
        return z.ZeroExt(24, m[addr])
    return z.simplify(z.Concat(*(m[addr + j] for j in reversed(range(width)))))


def read_image(file):
    memory = {}
    with file.open("rb") as f:
        elf = ELFFile(f)
        if (
            elf.elfclass != 32
            or not elf.little_endian
            or elf.get_section_by_name(".init_array")
        ):
            raise ValueError("invalid image")
        symbols = {
            s.name: s["st_value"]
            for s in elf.get_section_by_name(".symtab").iter_symbols()
        }
        text = elf.get_section_by_name(".text")
        code = {
            text["sh_addr"] + 4 * i: w
            for i, (w,) in enumerate(struct.iter_unpack("<I", text.data()))
        }
        digest = hashlib.sha256()
        for sec in sorted(elf.iter_sections(), key=lambda s: s["sh_addr"]):
            if not sec["sh_flags"] & 2 or not sec.data_size:
                continue
            addr = sec["sh_addr"]
            data = sec.data()
            digest.update(struct.pack("<II", addr, len(data)) + data)
            if addr < 0x10000 or addr + len(data) > STATE:
                raise ValueError("address overlap")
            if not sec["sh_flags"] & 4:
                for j, v in enumerate(data):
                    memory[addr + j] = z.BitVecVal(v, 8)
    return symbols, code, memory, digest.hexdigest()


def response(number, log):
    # Per-code occurrence, so equal prefixes couple the two environments.
    j = sum(n == number for n, *_ in log)
    if number == 829:
        return small("wire_count", 1) if j == 0 else lit(0)
    if number == 836:
        return z.If(z.ULT(lit(j), small("wifi_retries", 2)), lit(0), lit(3))
    if number == 839:
        return lit(1)
    if number in (850, 812):
        return z.BitVec(f"word_{number}_{j}", 32)
    if number in (823, 830, 833):
        return small(f"byte_{number}_{j}", 8)
    if number in (814, 822, 838, 844):
        return small(f"bit_{number}_{j}", 1)
    if number not in (
        1,
        2,
        810,
        811,
        813,
        815,
        816,
        820,
        821,
        824,
        825,
        826,
        827,
        828,
        831,
        832,
        834,
        835,
        837,
        840,
        841,
        842,
        843,
        845,
        846,
        847,
        848,
        849,
        851,
        852,
        853,
        854,
    ):
        raise ValueError(f"unmodeled call {number}")
    return lit(0)


def service(name, symbols, pc, r, m, log, rust):
    if pc == symbols["attach"]:
        if rust:
            raise ValueError("unexpected indirect import")
        index = sum(row[0] == 813 for row in log)
        if known(r[12]) != symbols[IRQ[name][index]]:
            raise ValueError("callback binding")
        code, a, b = 813, r[10], r[11]
    else:
        code, a, b = known(r[10]), r[11], r[12]
        if not rust and code in (853, 854):
            addr = known(a)
            for j, val in enumerate(b"ESP32-BT-Slave\0"):
                if known(get(m, addr + j, 1)) != val:
                    raise ValueError("device name")
            a = lit(0)
    ret = response(code, log)
    return log + [(code, a, b, ret)], ret


def concrete_under(value, guard):
    v = z.simplify(value)
    if z.is_bv_value(v):
        return v.as_long()
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=10000)
    solver.add(guard)
    if solver.check() != z.sat:
        raise ValueError("infeasible access")
    choice = solver.model().eval(v, model_completion=True).as_long()
    if sat(z.And(guard, v != choice)):
        raise ValueError("non-unique address")
    return choice


def queue_service(symbols, pc, r, m, log, rust):
    if pc == symbols["attach"]:
        if rust:
            raise ValueError("invalid callback")
        what = known(r[10])
        if what == 0:
            names = {2: "_Z17TaskWriteToSerialPv", 1: "_Z18TaskReadFromSerialPv"}
            if known(r[11]) != symbols[names[known(r[12])]]:
                raise ValueError("task binding")
        elif what == 1:
            dest = known(r[11])
            if not STACK - 2048 <= dest <= STACK - 65:
                raise ValueError("copy address")
            # Valid messages have n bytes, a NUL and length at offset 64.
            n = r[12]
            for i in range(64):
                put(m, dest + i, z.If(z.ULT(lit(i), n), small(f"rx{i}", 8), lit(0)), 1)
            put(m, dest + 64, n, 1)
        else:
            raise ValueError("unknown queue operation")
        return log, lit(0)
    op = known(r[10])
    if op == 822:
        ret = small("uart_available", 31)
    elif op == 863:
        ret = small("space", 4)
        ret = z.If(z.UGT(ret, 10), lit(10), ret)
    elif op == 823:
        ret = small(f"tx{sum(c[0]==823 for c in log)}", 8)
    elif op == 866:
        ret = small("length", 6)
    elif op == 868:
        ret = small(f"rx{known(r[11])}", 8)
    elif op in (860, 865):
        ret = lit(1)
    elif op in (1, 2, 861, 862, 864, 867, 869):
        ret = lit(0)
    else:
        raise ValueError(("unexpected service", op))
    return log + [(op, r[11], r[12], ret)], ret


def paths(name, image, index, rust):
    queue = name == "Queue"
    symbols, code, memory, _ = image
    flags = FLAGS.get(name, [])
    interrupts = (
        ["_Z18TaskReadFromSerialPv", "_Z17TaskWriteToSerialPv"]
        if queue
        else IRQ.get(name, [])
    )
    address = [symbols[k] for k in flags]
    width = 4 if name == "ConsumerControl" else 1
    mode = "rt" if rust else "cc"
    regs = [z.BitVec(f"{mode}_initial_{i}", 32) for i in range(32)]
    regs[:3] = [lit(0), lit(0), lit(STACK)]
    m = memory.copy()
    if rust:
        start = symbols["translated"]
        regs[10:13] = [lit(STATE), lit(min(2, index)), lit(max(0, index - 2))]
        for j in range(128):
            put(m, STATE + 4 * j, lit(0))
    else:
        start = symbols[(["_Z5setupv", "_Z4loopv"] + interrupts)[index]]
    if queue:
        if rust:
            regs[11:13] = [lit(index), lit(0)]
        elif index:
            put(m, symbols["QueueHandle"], lit(1))
    if index != 0:
        for j, addr in enumerate(address):
            put(
                m,
                STATE + 4 * j if rust else addr,
                small(f"flag{j}", 1),
                4 if rust else width,
            )
    work = [(start, regs.copy(), m, [], z.BoolVal(True), 0)]
    reached = set()
    finished = []
    while work:
        pc, r, m, log, guard, count = work.pop()
        while True:
            stopped = pc == 0
            if queue and not rust and index >= 2 and pc == symbols["operation"]:
                op = known(r[10])
                stopped = op in (822, 866) and any(c[0] == op for c in log)
            if queue and not rust and index == 3 and pc == symbols["attach"]:
                # A zero-length response models the blocking xQueueReceive.
                empty = z.And(guard, r[12] == 0)
                if sat(empty):
                    finished.append((empty, [lit(0)] * 128, log, count))
                guard = z.simplify(z.And(guard, r[12] != 0))
                if not sat(guard):
                    break
            if stopped:
                if queue and not rust:
                    if (pc == 0) != (index < 2) or known(
                        get(m, symbols["QueueHandle"])
                    ) != 1:
                        raise ValueError("queue invariant")
                if pc == 0 and sat(
                    z.And(
                        guard,
                        z.Or(
                            *(r[i] != regs[i] for i in (2, 3, 4, 8, 9, *range(18, 28)))
                        ),
                    )
                ):
                    raise ValueError("callee save")
                if rust:
                    output = [get(m, STATE + 4 * i) for i in range(128)]
                else:
                    output = [get(m, addr, width) for addr in address] + [lit(0)] * (
                        128 - len(address)
                    )
                if sat(
                    z.And(guard, z.Or(*(z.UGT(v, 1) for v in output[: len(address)])))
                ):
                    raise ValueError("not closed over Boolean state")
                finished.append((guard, output, log, count))
                break
            if count >= (4096 if queue else 640) or len(log) > (256 if queue else 100):
                raise ValueError("incomplete exploration")
            if pc in (symbols["operation"], symbols["attach"]):
                if queue:
                    log, ret = queue_service(symbols, pc, r, m, log, rust)
                else:
                    log, ret = service(name, symbols, pc, r, m, log, rust)
                pc = known(r[1])
                for j in (1, 5, 6, 7, *range(10, 18), *range(28, 32)):
                    r[j] = z.BitVec(f"{mode}_clobber_{count}_{len(log)}_{j}", 32)
                r[10] = ret
                continue
            if pc == symbols["unexpected"] or pc not in code:
                raise ValueError(("invalid PC", hex(pc)))
            reached.add(pc)
            count += 1
            w = code[pc]
            op, f, rd = w & 127, (w >> 12) & 7, (w >> 7) & 31
            a, b = r[(w >> 15) & 31], r[(w >> 20) & 31]
            imm = sx(w >> 20, 12)
            val = None
            nxt = pc + 4
            if op == 55:
                val = lit(w & ~4095)
            elif op == 23:
                val = lit(pc + (w & ~4095))
            elif op == 19 and f in (0, 3, 4, 7):
                val = {
                    0: a + imm,
                    3: z.If(z.ULT(a, lit(imm)), lit(1), lit(0)),
                    4: a ^ imm,
                    7: a & imm,
                }[f]
            elif op == 19 and f == 1 and w >> 25 == 0:
                val = a << (imm & 31)
            elif op == 51 and f == 0 and w >> 25 in (0, 32):
                val = a + b if w >> 25 == 0 else a - b
            elif (op == 3 and f in (2, 4)) or (op == 35 and f in (0, 2)):
                length = 4 if f == 2 else 1
                addr = concrete_under(
                    a + (sx((w >> 25) * 32 + rd, 12) if op == 35 else imm), guard
                )
                if addr % length:
                    raise ValueError("alignment")
                if op == 3:
                    val = get(m, addr, length)
                else:
                    stack = STACK - 2048 <= addr < STACK
                    valid = (
                        STATE <= addr < STATE + 512
                        if rust
                        else addr in address and length == width
                    )
                    if queue and not rust and index == 0:
                        valid = addr == symbols["QueueHandle"] and length == 4
                    if not (stack or valid):
                        raise ValueError(("invalid write", hex(addr)))
                    put(m, addr, b, length)
            elif op == 103 and f == 0:
                val = lit(pc + 4)
                nxt = known(a + imm) & ~1
            elif op == 111:
                val = lit(pc + 4)
                disp = (
                    ((w >> 31) << 20)
                    | (w & 0xFF000)
                    | (((w >> 20) & 1) << 11)
                    | (((w >> 21) & 1023) << 1)
                )
                nxt = pc + sx(disp, 21)
            elif op == 99 and f in (0, 1, 4, 6, 7):
                take = {0: a == b, 1: a != b, 4: a < b, 6: z.ULT(a, b), 7: z.UGE(a, b)}[
                    f
                ]
                disp = (
                    ((w >> 31) << 12)
                    | (((w >> 7) & 1) << 11)
                    | (((w >> 25) & 63) << 5)
                    | (((w >> 8) & 15) << 1)
                )
                branch = z.simplify(z.And(guard, take))
                if sat(branch):
                    work.append(
                        (pc + sx(disp, 13), r.copy(), m.copy(), log, branch, count)
                    )
                guard = z.simplify(z.And(guard, z.Not(take)))
                if not sat(guard):
                    break
            else:
                raise ValueError(("unsupported instruction", hex(pc), hex(w)))
            if val is not None and rd:
                r[rd] = z.simplify(val)
            pc = nxt
    if not finished or sat(z.Not(z.Or(*(g for g, *_ in finished)))):
        raise ValueError("missing input")
    return finished, reached


def changed(cpp, rust):
    for h, cs, calls, _ in cpp:
        for k, rs, other, _ in rust:
            if not sat(z.And(h, k)):
                continue
            if [t[0] for t in calls] != [t[0] for t in other]:
                return True
            terms = [x != y for x, y in zip(cs, rs, strict=True) if not x.eq(y)]
            for a, b in zip(calls, other, strict=True):
                terms.extend(
                    x != y for x, y in zip(a[1:], b[1:], strict=True) if not x.eq(y)
                )
            if terms and sat(z.And(h, k, z.Or(*terms))):
                return True
    return False


def witnesses(name, table, paths_by_entry):
    """Require a common input realizing every cell of Lean's native C++ table."""
    width = len(FLAGS.get(name, []))
    seen = set()
    total = 0
    for i, row in enumerate(table["rows"]):
        before = table["states"][i]
        for e in row:
            index = e["code"] + (e["arg"] if e["code"] == 2 else 0)
            after = table["states"][e["target"]]
            total += 1
            key = (tuple(before), json.dumps(e, sort_keys=True))
            if key in seen:
                continue
            seen.add(key)
            if any(after[width:]) or any(before[width:]):
                raise ValueError("projected state is incomplete")
            preset = [small(f"flag{j}", 1) == v for j, v in enumerate(before[:width])]
            candidates = []
            for machine in paths_by_entry[index]:
                disj = []
                for guard, state, calls, _ in machine:
                    if [c[0] for c in calls] != [c[0] for c in e["calls"]]:
                        continue
                    terms = [guard] + [
                        state[j] == v for j, v in enumerate(after[:width])
                    ]
                    for call, target in zip(calls, e["calls"], strict=True):
                        terms.extend(
                            x == y for x, y in zip(call[1:], target[1:], strict=True)
                        )
                    disj.append(z.And(*terms))
                candidates.append(z.Or(*disj))
            if not sat(z.And(*(preset + candidates))):
                raise ValueError(("no joint realization", name, i, e))
    return total, len(seen)


def check(name):
    image = read_image(OUT / name / "pair.elf")
    entries = []
    paths_by_entry = []
    for i in range(2 + len(IRQ.get(name, []))):
        cpp, cpcs = paths(name, image, i, False)
        rust, rpcs = paths(name, image, i, True)
        paths_by_entry.append((cpp, rust))
        for _, words, _, _ in cpp + rust:
            if any(known(x) != 0 for x in words[len(FLAGS.get(name, [])) :]):
                raise ValueError("unexpected persistent write")
        if changed(cpp, rust):
            raise ValueError((name, i, "mismatch"))
        if not i:
            # Flip the low immediate bit of the first setup ADDI that writes a1.
            # This changes the argument of the first device call.
            pc = min(x for x in rpcs if image[1][x] & 0x7FFF == 0x593)
            code = dict(image[1])
            code[pc] ^= 1 << 20
            variant = (image[0], code, *image[2:])
            bad, _ = paths(name, variant, i, True)
            if not changed(cpp, bad):
                raise ValueError("missed argument mutation")
            if any(
                sum(row[0] == 813 for row in calls) != len(IRQ.get(name, []))
                for _, _, calls, _ in cpp
            ):
                raise ValueError("missing callbacks")
        entries.append(
            dict(
                index=i,
                cpp=len(cpp),
                rust=len(rust),
                cpp_words=len(cpcs),
                rust_words=len(rpcs),
                longest=max(t[-1] for t in cpp + rust),
            )
        )
    source = (OUT / name / "table.json").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    if digest != next(
        row["table"]
        for row in json.loads((HERE / "results.json").read_bytes())
        if row["name"] == name
    ):
        raise ValueError("fixture drift")
    total, count = witnesses(name, json.loads(source), paths_by_entry)
    return dict(
        name=name,
        image=image[-1],
        table=digest,
        cells=total,
        distinct=count,
        difference="unsat",
        changed_argument="sat",
        entries=entries,
    )


if __name__ == "__main__":
    result = []
    for row in json.loads((HERE / "results.json").read_bytes()):
        name = row["name"]
        print(name, flush=True)
        result.append(check(name))
    (OUT / "pairs.json").write_text(json.dumps(result, indent=2) + "\n")
    entries = [e for r in result for e in r["entries"]]
    print(len(entries), sum(e["cpp"] for e in entries), sum(e["rust"] for e in entries))
