"""Build the firmware, isolate the loaded function and compare two emulator runs."""

import hashlib
import os
from pathlib import Path
import re
import selectors
import struct
import subprocess
import time
import sys

from image_layout import linked_layout, ORIGINAL
from step_trace import cross_check, frames

HERE = Path(__file__).resolve().parent
MAX = 2**32 - 1
START = 0xfffffffa
READINGS = [
    (0, 0, 0), (1, 2, 2), (MAX, 1, 2), (1, MAX, MAX), (MAX, MAX, MAX),
    (2047, 4095, 1000), (0, 100, 0), (10, 60, MAX),
    (2**31, 2**31, 1), (2**31, 1, 2), (65536, 65536, 65536), (0, 0, MAX),
]


def translate():
    # Render precisely the two modular operations of this expression from
    # the same parsed Rattle tree consumed by the Rust emitter.
    sys.path.insert(0, str(HERE.parents[1]))
    sys.path.insert(0, str(HERE.parent / "antt-sensor"))
    from sensor_contracts import render
    from r2r.rust import rust

    def lean(tree):
        if tree.op == "var" and tree.args[0] in params:
            return tree.args[0]
        op = {"wrapping_add": "+", "wrapping_mul": "*"}[tree.op]
        lhs, rhs = tree.args
        return f"({lean(lhs)} {op} {lean(rhs)})"

    functions = render((HERE / "kernel.rt").read_text())
    signatures = [("weighted", ["left", "right", "count"]), ("advance", ["total", "amount"])]
    declarations = []
    for fn, (name, params) in zip(functions, signatures, strict=True):
        if (fn.name != name or fn.ret != "u32" or fn.clauses or
                list(fn.args.items()) != [(p, "u32") for p in params]):
            raise ValueError("wrong signature or domain")
        declarations.append(
            f"def {name} ({' '.join(params)} : BitVec 32) : BitVec 32 := {lean(fn.body)}\n")
    Path("kernel.rs").write_text(rust(functions))
    Path("Parsed.lean").write_text("".join(declarations))


def build(relocated=False):
    translate()
    from stream_lower import emit
    Path("firmware.rs").write_text(emit((HERE / "firmware.rs").read_text()))
    Path("readings.rs").write_text(
        f"const START: u32 = {START};\n"
        f"const READINGS: &[(u32,u32,u32)] = &{READINGS};\n"
    )
    rustc = os.environ.get("RUSTC", "rustc")
    version = subprocess.check_output([rustc, "--version"], text=True).strip()
    if version != "rustc 1.97.0 (2d8144b78 2026-07-07)":
        raise ValueError(f"unexpected compiler {version}")
    args = [rustc, "--target", "riscv32imc-unknown-none-elf",
            "-C", "opt-level=2", "-C", "panic=abort"]
    if os.environ.get("RUST_SYSROOT"):
        args.extend(["--sysroot", os.environ["RUST_SYSROOT"]])
    subprocess.run([*args, "--edition", "2021", "--crate-type", "lib", "--emit=obj",
                    "kernel.rs", "-o", "kernel.o"], check=True)
    layout = HERE / "relocated.ld" if relocated else HERE.parent / "antt-c3-caller/layout.ld"
    linker = os.environ.get("LLD", "ld.lld")
    subprocess.run([*args, "--edition", "2024", "--crate-type", "bin", "-C", f"linker={linker}",
                    "-C", f"link-arg=-T{layout}", "-C", "link-arg=--no-relax",
                    "-C", "link-arg=kernel.o", "firmware.rs", "-o", "firmware.elf"],
                   check=True)
    return version


def window(data, name):
    """Read the full linked function under the single identity-mapped PT_LOAD."""
    if data[:7] != b"\x7fELF\x01\x01\x01":
        raise ValueError("expected little-endian ELF32")
    typ, arch, _, entry, ph, sh, _, _, psz, pn, ssz, sn, _ = struct.unpack_from(
        "<HHIIIIIHHHHHH", data, 16)
    if (typ, arch, psz, ssz) != (2, 243, 32, 40):
        raise ValueError("expected RV32 executable")
    segments = [struct.unpack_from("<8I", data, ph + i * psz) for i in range(pn)]
    seg, = [s for s in segments if s[0] == 1]
    _, base, addr, physical, length, memory, flags, _ = seg
    if not (physical == addr <= entry < addr + length and length <= memory
            and flags == 5 and base + length <= len(data)):
        raise ValueError("unexpected load mapping")
    sections = [struct.unpack_from("<10I", data, sh + i * ssz) for i in range(sn)]
    syms, = [s for s in sections if s[1] == 2 and s[9] == 16]
    names = sections[syms[6]]
    matches = []
    for pos in range(syms[4], syms[4] + syms[5], 16):
        k, pc, size, info, _, sec = struct.unpack_from("<IIIBBH", data, pos)
        at = names[4] + k
        symbol = data[at:data.index(0, at, names[4] + names[5])]
        if symbol == name.encode() and info & 15 == 2 and 0 < sec < sn:
            matches.append((pc, size))
    (pc, size), = matches
    if not (addr <= pc < pc + size <= addr + length and pc % 2 == 0):
        raise ValueError("bad function range")
    start = base + pc - addr
    return pc, start, data[start:start + size]


def boot(path, layout=ORIGINAL):
    qemu = os.environ.get("QEMU", "qemu-system-riscv32")
    cmd = [qemu, "-M", "esp32c3", "-accel", "tcg,one-insn-per-tb=on", "-nographic", "-nic", "none", "-device",
           f"loader,file={path.resolve()},cpu-num=0",
           "-d", "cpu,exec,nochain", "-D", str(path.with_suffix(".trace"))]
    last_pc = f"{layout.wait:08x}/".encode()
    data = bytearray()
    with subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as proc:
        try:
            with selectors.DefaultSelector() as sel:
                sel.register(proc.stdout, selectors.EVENT_READ)
                deadline = time.monotonic() + 25
                while time.monotonic() < deadline and len(data) <= 65536:
                    if not sel.select(0.2):
                        continue
                    chunk = proc.stdout.read1(4096)
                    if not chunk:
                        break
                    data.extend(chunk)
                    if data.endswith(b"END\n"):
                        # The final character precedes WFI. Allow the final CPU dump
                        # to reach the trace before requesting emulator shutdown.
                        trace = path.with_suffix(".trace")
                        stop = min(deadline, time.monotonic() + 2)
                        while time.monotonic() < stop:
                            tail = trace.read_bytes()[-2048:]
                            if last_pc in tail and b"x31/t6" in tail.split(last_pc)[-1]:
                                break
                            time.sleep(0.01)
                        break
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    proc.kill()
    path.with_suffix(".uart").write_bytes(data)
    data = data.removeprefix(b"Not initializing SPI Flash\n")
    if not re.fullmatch(rb"(SUM [0-9a-f]{8}\n)+END\n", data):
        raise ValueError(f"incomplete UART trace {data!r}")
    return [int(line[4:], 16) for line in data.splitlines()[:-1]]


def oracle(mutant=False):
    total = START
    rows = []
    for left, right, count in READINGS:
        total += (0 if mutant else left * count) + right * count
        rows.append(total & MAX)
    return rows


def calls(path, mutant=False):
    """Check the real ABI inputs, result, return address and register frame."""
    data = path.read_bytes()
    first = window(data, "r2r_weighted")[0]
    second = window(data, "r2r_advance")[0]
    main, _, body = window(data, "firmware_main")
    blocks = frames(path.with_suffix(".trace").read_text())
    trace = []
    for i, (pc, regs) in enumerate(blocks):
        if pc not in (first, second):
            continue
        # weighted executes C.ADD (or C.MV), MUL, C.JR. advance executes C.ADD, C.JR.
        length = 3 if pc == first else 2
        ret, after = blocks[i + length]
        if not main <= ret == regs[1] < main + len(body):
            raise ValueError("wrong return to firmware_main")
        if any(regs[j] != after[j] for j in range(32) if j != 10):
            raise ValueError("register frame mismatch")
        args = [regs[10], regs[11]] + ([regs[12]] if pc == first else [])
        trace.append((pc, args, after[10]))
    expected = []
    total = START
    for (left, right, count), new in zip(READINGS, oracle(mutant), strict=True):
        amount = (new - total) & MAX
        expected.append((first, [left, right, count], amount))
        expected.append((second, [total, amount], new))
        total = new
    if trace != expected:
        raise ValueError("wrong call sequence, arguments, or results")
    return trace


def exercise_image(relocated=False):
    version = build(relocated)
    path = Path("firmware.elf")
    data = path.read_bytes()
    pc, start, code = window(data, "r2r_weighted")
    other_pc, _, other = window(data, "r2r_advance")
    if code.hex() != "2e953305c5028280" or other.hex() != "2e958280":
        raise ValueError("unexpected instruction bytes")
    layout, image = linked_layout(data, READINGS, window)
    rows = boot(path, layout)
    if rows != oracle():
        raise ValueError(f"wrong accumulator results {rows}")
    # Change C.ADD a0,a1 to C.MV a0,a1 and require the exact new behavior.
    mutant = bytearray(data)
    mutant[start + 1] ^= 0x10
    changed = Path("lost-left.elf")
    changed.write_bytes(mutant)
    altered = boot(changed, layout)
    if altered == rows or altered != oracle(mutant=True):
        raise ValueError("mutated firmware missed its predicted behavior")
    steps = cross_check(path, rows, layout)
    changed_steps = cross_check(changed, altered, layout)
    print("QEMU register transitions to WFI:", steps["transitions"], changed_steps["transitions"])
    return dict(steps=steps, mutation_steps=changed_steps, layout=layout.document(),
                image_sha256=hashlib.sha256(image).hexdigest(),
                rustc=version, weighted=[hex(pc), code.hex()],
                advance=[hex(other_pc), other.hex()],
                source_sha256=hashlib.sha256((HERE / "kernel.rt").read_bytes()).hexdigest(),
                contract_sha256=hashlib.sha256((HERE.parent / "antt-sensor/src/lib.rt").read_bytes()).hexdigest(),
                rust_sha256=hashlib.sha256(Path("kernel.rs").read_bytes()).hexdigest(),
                elf_sha256=hashlib.sha256(data).hexdigest(), observations=rows,
                mutation_observations=altered, calls=calls(path),
                mutation_calls=calls(changed, mutant=True))

def exercise():
    """Rebuild and boot two placements from the same translated Rust."""
    primary = exercise_image()
    here = Path.cwd()
    shifted = here / "relocated"
    shifted.mkdir()
    try:
        os.chdir(shifted)
        second = exercise_image(relocated=True)
    finally:
        os.chdir(here)
    for name in ("kernel.rs", "kernel.o", "Parsed.lean", "firmware.rs", "readings.rs"):
        if (here / name).read_bytes() != (shifted / name).read_bytes():
            raise ValueError(f"build inputs changed across layouts: {name}")
    for field in ("observations", "mutation_observations"):
        if primary[field] != second[field]:
            raise ValueError("linker placement changed UART output")
    if (any(primary["layout"][k] == v for k, v in second["layout"].items())
            or primary["image_sha256"] == second["image_sha256"]):
        raise ValueError("expected independent loader, code and buffer placements")
    primary["relocated"] = second
    return primary
