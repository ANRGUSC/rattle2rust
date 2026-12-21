"""Independent, bounded trace check for the two linked C3 images.

QEMU logs a pre-state at each instruction. Check the PC and all integer
registers after each step against the next pre-state. RAM inputs come from
the ELF. Check store addresses and values separately, including UART output.
This checker only accepts instruction forms needed by this fixture.
"""
import hashlib
import re
import struct

from image_layout import ORIGINAL

BASE = ORIGINAL.entry
WAIT = ORIGINAL.wait
UART = 0x60000000
MASK = (1 << 32) - 1


def frames(text):
    result = []
    for block in re.split(r"(?m)^Trace \d+: ", text)[1:]:
        header = re.match(r"[^\n]*?\[[^/]+/([0-9a-f]+)/", block)
        pc = re.search(r"(?m)^ pc\s+([0-9a-f]+)$", block)
        regs = re.findall(r"\bx(\d+)/\w+\s+([0-9a-f]{8})\b", block)
        if (not header or not pc or int(pc[1], 16) != int(header[1], 16)
                or [int(i) for i, _ in regs] != list(range(32))):
            raise ValueError("incomplete or inconsistent QEMU pre-state")
        result.append((int(pc[1], 16), tuple(int(v, 16) for _, v in regs)))
    return result


def signed(n, width):
    return n - (1 << width) if n >> (width - 1) else n


def step(pc, r, image, loads, stores, layout=ORIGINAL):
    def bits(i, n):
        return (x >> i) & ((1 << n) - 1)

    def load(address):
        address &= MASK
        if not layout.samples <= address < layout.samples + 144 or address % 4:
            raise ValueError("unexpected load")
        loads.append(address)
        return struct.unpack_from("<I", image, address - layout.entry)[0]

    if pc % 2 or not layout.entry <= pc < layout.samples or r[0] != 0:
        raise ValueError("bad PC or x0")
    x = struct.unpack_from("<I", image, pc - layout.entry)[0]
    q, rd, a, b = bits(0, 2), bits(7, 5), bits(15, 5), bits(20, 5)
    out = list(r)
    nxt = pc + (4 if q == 3 else 2)
    if q == 3:
        op, f, imm = bits(0, 7), bits(12, 3), signed(x >> 20, 12)
        if op == 0x37:
            out[rd] = x & ~4095
        elif op == 0x17:
            out[rd] = pc + (x & ~4095)
        elif op == 0x67 and f == 0:
            out[rd], nxt = nxt, (r[a] + imm) & ~1
        elif op == 0x13 and f == 0:
            out[rd] = r[a] + imm
        elif op == 0x13 and f == 7:
            out[rd] = r[a] & imm
        elif op == 0x13 and f in (1, 5) and 0 <= imm < 32:
            out[rd] = r[a] << imm if f == 1 else r[a] >> imm
        elif op == 0x33 and f == 0 and x >> 25 == 1:
            out[rd] = r[a] * r[b]
        elif op == 3 and f == 2:
            out[rd] = load(r[a] + imm)
        elif op == 0x23 and f == 2:
            off = signed(((x >> 25) << 5) | rd, 12)
            stores.append(((r[a] + off) & MASK, r[b]))
        elif op == 0x63 and f in (0, 6, 7):
            off = bits(31, 1)*4096 + bits(7, 1)*2048 + bits(25, 6)*32 + bits(8, 4)*2
            if {0: r[a] == r[b], 6: r[a] < r[b], 7: r[a] >= r[b]}[f]:
                nxt = pc + signed(off, 13)
        else:
            raise ValueError(f"unhandled instruction {x:08x} at {pc:x}")
    else:
        f, rs, hi = bits(13, 3), bits(2, 5), bits(12, 1)
        small, dst = 8 + bits(7, 3), 8 + bits(2, 3)
        if q == 2 and f == 6:
            off = bits(9, 4)*4 + bits(7, 2)*64
            stores.append(((r[2] + off) & MASK, r[rs]))
        elif q == 2 and f == 4 and rd and rs:
            out[rd] = (r[rd] if hi else 0) + r[rs]
        elif q == 2 and f == 4 and rd and not rs and not hi:
            nxt = r[rd] & ~1
        elif q == 0 and f in (2, 6):
            address = (r[small] + bits(6, 1)*4 + bits(10, 3)*8 + bits(5, 1)*64) & MASK
            if f == 2:
                out[dst] = load(address)
            else:
                stores.append((address, r[dst]))
        elif q == 1 and f in (0, 2) and rd:
            out[rd] = (r[rd] if f == 0 else 0) + signed(hi*32 + rs, 6)
        elif q == 1 and f == 3 and rd == 2:
            off = hi*512 + bits(3, 2)*128 + bits(5, 1)*64 + bits(2, 1)*32 + bits(6, 1)*16
            out[2] = r[2] + signed(off, 10)
        elif q == 1 and f == 4 and bits(10, 3) == 0:
            out[small] = r[small] >> rs
        elif q == 1 and f == 5:
            off = (hi*2048 + bits(8, 1)*1024 + bits(9, 2)*256 + bits(6, 1)*128
                   + bits(7, 1)*64 + bits(2, 1)*32 + bits(11, 1)*16 + bits(3, 3)*2)
            nxt = pc + signed(off, 12)
        else:
            raise ValueError(f"unhandled compressed instruction {x & 65535:04x} at {pc:x}")
    out[0] = 0
    return nxt & MASK, tuple(v & MASK for v in out)


def validate(states, image, output, layout=ORIGINAL):
    if not states or states[0][0] != layout.entry or states[-1][0] != layout.wait:
        raise ValueError("trace must cover ELF entry through first WFI")
    if struct.unpack_from("<I", image, layout.wait - layout.entry)[0] != 0x10500073:
        raise ValueError("expected WFI")
    loads, stores = [], []
    for i, (pc, r) in enumerate(states[:-1]):
        if step(pc, r, image, loads, stores, layout) != states[i+1]:
            raise ValueError(f"state mismatch at step {i}, PC {pc:#x}")
    if loads != list(range(layout.samples, layout.samples + 144, 4)):
        raise ValueError("unexpected sample accesses")
    initial = states[0][1]
    saved = [layout.entry+12, initial[8], initial[9], *initial[18:27]]
    stack = [(0x3fcbfffc-4*i, x) for i, x in enumerate(saved)]
    if stores != stack + [(UART, x) for x in output]:
        raise ValueError("stack or UART store mismatch")
    return dict(transitions=len(states)-1, unique_pcs=len({pc for pc, _ in states}),
                sample_loads=len(loads), stack_stores=len(stack), uart_stores=len(output),
                stop_pc=hex(layout.wait), uart_sha256=hashlib.sha256(output).hexdigest())


def cross_check(path, rows, layout=ORIGINAL):
    data = path.read_bytes()
    ph = struct.unpack_from("<I", data, 28)[0]
    _, offset, address, _, length, *_ = struct.unpack_from("<8I", data, ph)
    if address != layout.entry or struct.unpack_from("<I", data, 24)[0] != layout.entry:
        raise ValueError("unexpected segment or entry")
    image = data[offset:offset+length]
    states = frames(path.with_suffix(".trace").read_text())
    output = ("".join(f"SUM {value:08x}\n" for value in rows) + "END\n").encode("ascii")
    report = validate(states, image, output, layout)
    # Corrupt a non-result register just before WFI. A UART-only check would miss this.
    pc, last = states[-1]
    changed = (pc, last[:17] + (last[17] ^ 1,) + last[18:])
    try:
        validate(states[:-1] + [changed], image, output, layout)
    except ValueError as exc:
        if str(exc) != f"state mismatch at step {len(states)-2}, PC {states[-2][0]:#x}":
            raise
    else:
        raise ValueError("changed final register accepted")
    report["changed_x17_rejected"] = True
    return report
