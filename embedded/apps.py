"""Run entire event streams against independent Python state machines."""

import hashlib, random, struct, subprocess, os, json
from fields import HERE, OUT, fields, source
from r2r.build import compile_rs, command, lld
from r2r.front import parse, demand
from r2r.rust import rust
from r2r.grammar import grammar
from elftools.elf.elffile import ELFFile


# Fixed offsets from the peripheral documentation, independent of the selector.
def framer(s, v, r):
    data = v % 256
    if s >= 2**31:
        s = 0
    if data == r % 256:
        return 2**31 + s
    return 256 * min(s // 256 + 1, 8388607) + (s % 256 ^ data)


def pulses(s, v, r):
    if v <= (r // 32) % 256:
        return s
    return min(255, 1 + s // 2**24) * 2**24 + min(2**24 - 1, s % 2**24 + v)


def fader(s, v, r):
    target = min(v, 1023)
    delta = target - s
    step = r % 1024
    return s + max(-step, min(step, delta))


def backlog(s, v, r):
    n = (3 * (s % 128) + r % 128 + 2) // 4
    hi = max(2, min(127, v))
    return n + 128 * int(n >= hi or (s >= 128 and 2 * n > hi))


def watchdog(s, v, r):
    pending = r // 4 % 64
    age = 0 if v % 2 or not pending else min(65535, s % 65536 + 1)
    peak = max(s // 65536 % 64, pending)
    return age + peak * 65536 + (2**31 if age >= 8 else 0)


APPS = {
    "framer": (0, framer, [(10, v) for v in b"abc\n\nhello\n"]),
    "pulses": (
        75,
        pulses,
        [(5 << 5, v) for v in [0, 4, 5, 6, 300, 0xFFFFFFFF] + [9] * 256],
    ),
    "fader": (
        87,
        fader,
        [
            (step, v)
            for step, v in [
                (0, 512),
                (1, 512),
                (511, 512),
                (20, 505),
                (1023, 1024),
                (1023, 0),
            ]
        ],
    ),
    "backlog": (78, backlog, [(x, 64) for x in [127] * 10 + [60] * 5 + [0] * 12]),
    "watchdog": (92, watchdog, [(252, 0)] * 10 + [(4, 1), (0, 0), (4, 0)]),
}


def link(app, reader, arch):
    root = OUT / arch / app
    root.mkdir(parents=True, exist_ok=True)
    text = (HERE / "apps" / (app + ".rt")).read_text()
    fs = parse(source(*reader) + "\n" + text)
    demand([f.name for f in fs] == [reader[0], app], "wrong reader or step")
    src = root / "app.rs"
    src.write_text(rust(fs))
    compile_rs(src, root / "app.o", arch)
    command(
        [
            os.getenv("CLANG", "clang-19"),
            "--target=riscv32-unknown-elf",
            "-march=" + arch,
            "-mabi=ilp32",
            "-DREADER=r2r_" + reader[0],
            "-DSTEP=r2r_" + app,
            "-c",
            HERE / "apps/stream.S",
            "-o",
            root / "stream.o",
        ]
    )
    exe = root / (app + ".elf")
    command(
        [
            lld(),
            "-flavor",
            "gnu",
            "-m",
            "elf32lriscv",
            "--no-relax",
            "-Ttext",
            "0x42010000",
            "-e",
            "_start",
            root / "stream.o",
            root / "app.o",
            "-o",
            exe,
        ]
    )
    with exe.open("rb") as fp:
        e = ELFFile(fp)
        (symbol,) = e.get_section_by_name(".symtab").get_symbol_by_name(
            "r2r_" + reader[0]
        )
        sec = e.get_section(symbol["st_shndx"])
        offset = symbol["st_value"] - sec["sh_addr"]
        raw = sec.data()[offset : offset + symbol["st_size"]]
        (prior,) = [
            r
            for r in json.loads((HERE / "runs.json").read_text())
            if r["arch"] == arch and r["name"] == reader[0]
        ]
        demand(raw.hex() == prior["text"], "linked decoder changed")
        return exe, sec.data_size


def test(app, arch):
    index, oracle, prefix = APPS[app]
    reader = list(fields())[index]
    exe, size = link(app, reader, arch)
    rng = random.Random(250 + index)
    events = prefix + [
        (
            rng.getrandbits(32),
            rng.choice([0, 1, 255, 1023, 2**32 - 1, rng.getrandbits(32)]),
        )
        for _ in range(4096)
    ]
    state = 0
    packed = bytearray()
    expected = bytearray()
    for reg, v in events:
        packed.extend(struct.pack("<II", reg, v))
        state = oracle(state, v, reg)
        expected.extend(struct.pack("<I", state))
    for data, want, rc in [(packed, expected, 0), (b"", b"", 0)] + [
        (packed[: 8 + i], expected[:4], 2) for i in range(1, 8)
    ]:
        p = subprocess.run(
            ["qemu-riscv32", exe], input=data, capture_output=True, timeout=15
        )
        demand(
            p.returncode == rc and p.stdout == want,
            f"{app} status {p.returncode} {p.stderr[:200]} output {p.stdout[:40]!r} expected {want[:40]!r}",
        )
    return dict(
        app=app,
        arch=arch,
        reader=reader[0],
        text_bytes=size,
        events=len(events),
        elf_sha256=hashlib.sha256(exe.read_bytes()).hexdigest(),
        trace_sha256=hashlib.sha256(expected).hexdigest(),
    )


if __name__ == "__main__":
    text = "\n".join((HERE / "apps" / (name + ".rt")).read_text() for name in APPS)
    print("Grammar:", grammar(text, OUT / "grammar"))
    results = []
    for app in APPS:
        for arch in ("rv32im", "rv32imc"):
            row = test(app, arch)
            print(app, arch, row["events"], row["text_bytes"], flush=True)
            results.append(row)
    (OUT / "apps.json").write_text(json.dumps(results, indent=2) + "\n")
