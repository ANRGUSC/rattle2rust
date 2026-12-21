"""Exercise the linked sensor loop from synthetic initial states in local QEMU."""
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import struct
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "antt-c3-example"))
from firmware import READINGS, boot, window
from image_layout import linked_layout
from step_trace import frames, step

MAX = 2**32 - 1
UART = 0x60000000
SEED = 0xC3A77


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def cases():
    rng = Random(SEED)
    yield 0, [(MAX, MAX, MAX)]
    yield MAX, [(1, 0, 1), (0, MAX, 1), (MAX, MAX, 0)]
    # Equal final totals, different prefixes. Checking just x8 misses this pair.
    yield 0x80000000, [(1, 2, 3), (4, 5, 6)]
    yield 0x80000000, [(4, 5, 6), (1, 2, 3)]
    for n in (7, 11, 12, 13, 17, 31):
        yield rng.getrandbits(32), [tuple(rng.getrandbits(32) for _ in range(3))
                                    for _ in range(n)]


def reference(start, readings, lost):
    rows = []
    for left, right, count in readings:
        start += right * count
        if not lost:
            start += left * count
        rows.append(start % 2**32)
    return rows


def harness(elf, layout, image, regs, readings):
    """Wrap the exact loaded bytes in a temporary two-segment ELF.

    Use an independent IRAM segment for the initializer and readings. No
    original entry instruction, constant or sample is replaced.
    """
    pc = 0x40390000
    require(layout.entry + len(image) <= pc, "overlapping harness")
    code = bytearray()
    for rd, value in enumerate(regs[1:], 1):
        # LUI followed by ADDI with a sign-extended low 12 bits.
        upper = (value + 2048) & 0xfffff000
        code += struct.pack("<II", upper | rd << 7 | 0x37,
                            (value & 4095) << 20 | rd << 15 | rd << 7 | 0x13)
    # JAL x0 to the actual loop head, preserving all 32 input registers.
    delta = layout.main + 0x5c - (pc + len(code))
    require(-2**20 <= delta < 2**20 and delta % 2 == 0, "bad JAL")
    code += struct.pack("<I", ((delta >> 20 & 1) << 31 | (delta >> 1 & 1023) << 21
                              | (delta >> 11 & 1) << 20 | (delta & 0xff000) | 0x6f))
    samples = regs[9] - 8
    require(pc + len(code) <= samples < 0x403a0000, "bad data location")
    code.extend(bytes(samples - pc - len(code)))
    code.extend(b"".join(struct.pack("<III", *row) for row in readings))
    header = bytearray(elf[:52])
    struct.pack_into("<III", header, 24, pc, 52, 0)
    struct.pack_into("<4H", header, 44, 2, 0, 0, 0)
    offset = 52 + 2 * 32
    for addr, payload in ((layout.entry, image), (pc, code)):
        header.extend(struct.pack("<8I", 1, offset, addr, addr,
                                  len(payload), len(payload), 5, 4))
        offset += len(payload)
    return header + image + code


def probe(path, elf, start, readings, rng, lost, shorten=False):
    layout, image = linked_layout(elf, READINGS, window)
    samples = 0x40391000 + 4 * rng.randrange(1024)
    regs = [0] + [rng.getrandbits(32) for _ in range(31)]
    count = len(readings) - int(shorten)
    regs[8:10] = [start, samples + 8]
    regs[18:27] = [83, 85, 77, 32, 5, 10, 160, UART, regs[9] + 12 * count]
    path.write_bytes(harness(elf, layout, image, regs, readings))
    expected = reference(start, readings[:count], lost)
    observed = boot(path, layout)
    require(observed == expected, "serial prefix totals")
    states = frames(path.with_suffix(".trace").read_text())
    loop = states[63:]  # 31 LUI/ADDI pairs and one JAL
    require(loop[0] == (layout.main + 0x5c, tuple(regs)), "loop head state")
    require(loop[-1][0] == layout.wait, "missing WFI")
    trailer, = [r for pc, r in loop if pc == layout.main + 0x146]
    require((trailer[8], trailer[9], trailer[26]) == (expected[-1], regs[26], regs[26]),
            "wrong exit state")
    loads, stores = [], []
    # step() bounds loads to twelve triples. Slide its read window over
    # the external buffer at each iteration, and independently check every
    # address and value through WFI. Never supply the original sample array.
    memory = bytearray(image)
    memory.extend(bytes(samples - layout.entry - len(memory)))
    memory.extend(b"".join(struct.pack("<III", *row) for row in readings))
    current = layout
    for (pc, r), after in zip(loop, loop[1:]):
        if pc == layout.main + 0x5c:
            current = replace(layout, samples=r[9] - 8)
        require(step(pc, r, memory, loads, stores, current) == after,
                f"transition at {pc:#x}")
    require(loads == list(range(samples, samples + 12 * count, 4)), "load sequence")
    output = ("".join(f"SUM {total:08x}\n" for total in expected) + "END\n").encode()
    require(stores == [(UART, value) for value in output], "ordered MMIO stores")
    return observed, len(stores), len(loop) - 1


def exercise(root, path):
    rng = Random(SEED + 1)
    original = (root / "firmware.elf").read_bytes()
    changed = (root / "lost-left.elf").read_bytes()
    _, offset, _ = window(original, "r2r_weighted")
    mutant = bytearray(original)
    mutant[offset + 1] ^= 0x10
    require(mutant == changed, "wrong lost-left control")
    runs = stores = steps = 0
    prefixes = []
    for start, readings in cases():
        pair = []
        state = rng.getstate()
        for lost, data in enumerate((original, changed)):
            rng.setstate(state)
            rows, writes, transitions = probe(path, data, start, readings, rng, lost)
            runs += 1
            stores += writes
            steps += transitions
            pair.append(rows)
        require(pair[0] != pair[1], "lost-left not distinguished")
        prefixes.append(pair[0])
    require(prefixes[2][-1] == prefixes[3][-1] and prefixes[2] != prefixes[3],
            "permutation control")
    rng.setstate(state)  # Repeat the last run with only x26 changed.
    short, writes, transitions = probe(path, original, start, readings, rng, False, True)
    require(short == prefixes[-1][:-1], "early limit control")
    layout, _ = linked_layout(original, READINGS, window)
    return dict(main=hex(layout.main), elf_sha256=sha256(original).hexdigest(), runs=runs + 1,
                stores=stores + writes, transitions=steps + transitions,
                lengths=list(map(len, prefixes)), prefix_sha256=sha256(
                    json.dumps(prefixes).encode()).hexdigest())


def main(root):
    with TemporaryDirectory() as tmp:
        results = [exercise(directory, Path(tmp) / "trial.elf")
                   for directory in (root, root / "relocated")]
    require(results[0]["main"] != results[1]["main"], "duplicate placement")
    require(results[0]["prefix_sha256"] == results[1]["prefix_sha256"], "relocation")
    print(json.dumps(dict(seed=SEED, placements=results), indent=2))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
