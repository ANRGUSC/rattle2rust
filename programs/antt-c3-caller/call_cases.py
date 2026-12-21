"""Recover concrete guard entries, including word memory, from a one-step trace.

Only observed loads before the corresponding store constrain initial RAM.
The Lean interpreter replays all stores in one shared memory across calls.
"""
from pathlib import Path

from shape_replay import OUTCOMES, decode_blocks, digest, run_c3

GUARD = 0x40381282
FIRST = 0x403800C4
FIRST_RETURN = 0x403812A0
SECOND = 0x40381494
SECOND_RETURN = 0x403812B2
EXIT = 0x403812E0
PAIR = 0x40380D7E
SAVED = (2, 8, 9, *range(18, 28))


def initial_memory(data, symbols, states):
    """Read little-endian words and bytes, checking repeated and stack reads."""
    initial, current = {}, {}

    def fetch(p):
        for start, size, offset in symbols.values():
            if start <= p < start + size:
                i = offset + p - start
                return int.from_bytes(data[i:i+4], "little")
        raise ValueError(f"missing instruction at {p:#x}")

    def load(p, n, v):
        if p % n:
            raise ValueError("unaligned sample")
        for i, b in enumerate(v.to_bytes(n, "little")):
            if p+i not in current:
                initial[p+i] = current[p+i] = b
            if current[p+i] != b:
                raise ValueError(f"inconsistent load at {p+i:#x}")

    for (pc, r), (_, after) in zip(states, states[1:]):
        w = fetch(pc)

        def bits(i, n):
            return (w >> i) & ((1 << n) - 1)

        q, f = bits(0, 2), bits(13, 3)
        if q == 3 and bits(0, 7) == 3:  # LW, LBU
            k = bits(12, 3)
            if k not in (2, 4):
                raise ValueError("unsupported load")
            off = bits(20, 12) - bits(31, 1)*4096
            load(r[bits(15, 5)] + off, 4 if k == 2 else 1, after[bits(7, 5)])
        elif q == 0 and f == 2:  # C.LW
            off = bits(5, 1)*64 + bits(10, 3)*8 + bits(6, 1)*4
            load(r[8+bits(7, 3)] + off, 4, after[8+bits(2, 3)])
        elif q == 2 and f == 2:  # C.LWSP
            off = bits(2, 2)*64 + bits(12, 1)*32 + bits(4, 3)*4
            load(r[2]+off, 4, after[bits(7, 5)])
        elif q == 2 and f == 6:  # C.SWSP
            off = bits(7, 2)*64 + bits(9, 4)*4
            if r[2] % 4:
                raise ValueError("unaligned stack")
            for i, b in enumerate(r[bits(2, 5)].to_bytes(4, "little")):
                current[r[2]+off+i] = b
        elif (q == 3 and bits(0, 7) == 0x23) or (q == 0 and f == 6):
            raise ValueError("unexpected store")
    return {p: sum(initial.get(p+i, 0) << (i*8) for i in range(4))
            for p in sorted({i & ~3 for i in initial})}


def captured(trace, dispatcher):
    """Slice from is_parted guard up to rejection or the final pair call."""
    case, states = None, []
    cases, captures = [], []
    for pc, r in decode_blocks(trace):
        if pc == dispatcher:
            if states:
                raise ValueError("unfinished guard at case switch")
            case = r[10]
            cases.append(case)
        if pc == GUARD:
            if states or case is None:
                raise ValueError("unexpected guard entry")
            after = False
        elif not states:
            continue
        if set(r) != set(range(32)) or r[0] != 0:
            raise ValueError("incomplete CPU state")
        states.append((pc, r))
        if pc == SECOND_RETURN:
            after = True
        if after and pc in (EXIT, PAIR):
            captures.append((case, states))
            states = []
    if states or cases != list(range(len(OUTCOMES))):
        raise ValueError("incomplete optimizer trace")
    if [case for case, _ in captures] != [i for i in range(1, 11) for _ in range(2)]:
        raise ValueError("expected two guarded calls for each nonzero case")
    return captures


def check_returns(states):
    pcs = [pc for pc, _ in states]
    if any(pcs.count(p) != 1 for p in (FIRST, FIRST_RETURN, SECOND, SECOND_RETURN)):
        raise ValueError("unexpected guard calls")
    a, b = pcs.index(FIRST_RETURN), pcs.index(SECOND_RETURN)
    if pcs.index(FIRST) != 10 or pcs.index(SECOND) != a+6 or not 10 < a < a+6 < b:
        raise ValueError("wrong call order")
    for start, end in ((10, a), (a+6, b)):
        _, before = states[start]
        pc, after = states[end]
        if before[1] != pc or any(before[k] != after[k] for k in SAVED):
            raise ValueError("ABI frame or return link changed")
    return a, b


def check_lookup(states, start, end, mem):
    """Cross-check the fresh lookup theorem against the fixture's nonaliasing RAM."""
    walk = states[start][1][10]
    table = mem[walk + 20]
    requested = mem[walk] | mem[walk + 4] << 32
    newest = mem[table + 1408] | mem[table + 1412] << 32
    count = mem[table + 1416]
    if requested > newest or not 1 <= count <= 64:
        raise ValueError("fixture left the fresh lookup domain")
    at = start + (72 if requested >> 32 == newest >> 32 else 73)
    if at + 14 >= end or states[at][0] != 0x4038158A:
        raise ValueError("lookup did not reach the proved bucket selection")
    selected = states[at][1]
    index = selected[13]
    if selected[25] != table or selected[21] != count-1 or index >= count:
        raise ValueError("wrong table, bucket mask or index")
    head = mem[table + 1152 + 4*index] & 0x1FFFFF
    cutoff = mem[table + 1424] if requested == newest else 0
    pc, branch = states[at+14]
    stop = head <= cutoff
    if (branch[15], branch[13], pc) != (head, cutoff, 0x40381714 if stop else 0x403815B8):
        raise ValueError("bucket head, cutoff or successor changed")
    if stop and (end != at+31 or states[end][1][10] != 0):
        raise ValueError("cutoff did not take the proved false return")
    return dict(index=index, head=head, cutoff=cutoff, stopped=stop)


def render(data, symbols, captures):
    lines = ["import Calls", "namespace ShapeEdges", "open CPU",
             "structure Input where", "  initial : State", "  words : Nat",
             "  alone : Nat", "  tail : Nat"]
    details, names = [], []
    for i, (case, states) in enumerate(captures):
        a, b = check_returns(states)
        mem = initial_memory(data, symbols, states)
        r = states[0][1]
        row, func = mem[r[12]+132], mem[r[10]+12]
        words, alone = states[a][1][10], states[b][1][10]
        wanted = (i % 2, int((case in (1, 3, 4, 5, 6) and i % 2 == 0) or
                             (case == 2 and i % 2 == 1)))
        if (words, alone) != wanted or row >= 2**21:
            raise ValueError("wrong call results or out-of-range row")
        first, second = states[10][1], states[a+6][1]
        if (first[10], first[11]) != (func, row):
            raise ValueError("words_below arguments changed")
        if (second[10], second[11], second[12]) != (r[10], r[13], words & 1):
            raise ValueError("was_loaded_alone arguments changed")
        pc, end = states[-1]
        if alone:
            index = max(row - (words & 1), 0)
            if (pc, end[10], end[11], end[1], end[2]) != (
                    PAIR, func, index, mem[r[2]+44], r[2]+48):
                raise ValueError("incorrect pair edge")
        elif (pc, end[10]) != (EXIT, 0):
            raise ValueError("incorrect rejection edge")
        name = f"input{i}"
        names.append(name)
        lines.append(f"def {name} : Input := ⟨⟨{GUARD:#x}, fun i => match i with")
        lines.extend(f"  | {k} => {v:#x}" for k, v in sorted(r.items()) if v)
        lines.append("  | _ => 0, fun p => match p.toNat with")
        lines.extend(f"  | {k:#x} => {v:#x}" for k, v in mem.items() if v)
        lines.append(f"  | _ => 0⟩, {a-10}, {b-a-6}, {len(states)-1-b}⟩")
        details.append(dict(case=case, steps=len(states)-1, initial_words=len(mem),
                            words_below=states[a][1][10], was_loaded_alone=states[b][1][10],
                            boundary=hex(states[-1][0]), lookup=check_lookup(states, a+6, b, mem)))
    lines.append("def inputs : List Input := [" + ", ".join(names) + "]")
    lines.append("end ShapeEdges")
    return "\n".join(lines) + "\n", details


def replay(data, symbols, elf, qemu):
    trace = Path(elf).with_suffix(".calls.trace")
    dispatcher = symbols["case_dispatch"][0]
    # Skip the harness's large initialization loops. Keep each complete
    # guard traversal, including the two nested calls and the caller tail.
    ranges = [(dispatcher, 2)] + [symbols[k][:2] for k in
              ("words_below", "was_loaded_alone", "lower_row", "is_pair", "is_parted")]
    intervals = ",".join(f"{pc:#x}..{pc+n-1:#x}" for pc, n in ranges)
    if run_c3(qemu, elf, trace, intervals) != OUTCOMES:
        raise ValueError("optimizer UART mismatch in single-step mode")
    captures = captured(trace, dispatcher)
    source, details = render(data, symbols, captures)
    stopped = sum(row["lookup"]["stopped"] for row in details)
    if stopped != 11:
        raise ValueError("unexpected number of first bucket rejections")
    # A change to a saved register on return must fail even with unchanged UART.
    for pc in (FIRST_RETURN, SECOND_RETURN):
        altered = captures[0][1].copy()
        i = next(i for i, (p, _) in enumerate(altered) if p == pc)
        regs = altered[i][1].copy()
        regs[27] ^= 1
        altered[i] = (pc, regs)
        try:
            check_returns(altered)
        except ValueError as exc:
            if str(exc) != "ABI frame or return link changed":
                raise
        else:
            raise ValueError("changed return register passed")
    # Corrupt the head at the decision while leaving both returns untouched.
    altered = captures[0][1].copy()
    a, b = check_returns(altered)
    mem = initial_memory(data, symbols, altered)
    i = next(i for i, (p, _) in enumerate(altered) if p == 0x4038158A) + 14
    pc, regs = altered[i]
    changed = regs.copy()
    changed[15] ^= 1
    altered[i] = (pc, changed)
    try:
        check_lookup(altered, a+6, b, mem)
    except ValueError as exc:
        if str(exc) != "bucket head, cutoff or successor changed":
            raise
    else:
        raise ValueError("changed bucket head passed")
    return source, dict(windows=details, return_mutants_rejected=2, first_bucket_rejections=stopped,
                        bucket_mutants_rejected=1,
                        total_steps=sum(case["steps"] for case in details),
                        call_inputs_sha256=digest(source.encode()), trace_sha256=digest(trace.read_bytes()))
