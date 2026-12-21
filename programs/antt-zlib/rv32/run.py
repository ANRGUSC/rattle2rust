"""Project the pinned upstream app, build bounded RV32IMC firmware and check its UART report."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import shutil
import subprocess
import time
import zlib

from lower import HERE, REV, need, project, sha


CASES = (b"", b"\0", b"A\0B\0C", bytes(range(256)))


def compile_image(out, c3):
    base, arena, stack, capacity = ((0x40380000, 0x3fc98000, 0x3fcc0000, 80 << 10) if c3 else
                                    (0x80000000, 0x80100000, 0x81000000, 8 << 20))
    data = ",\n".join("&" + str(list(s)) for s in CASES)
    if not c3:
        data += ', include_bytes!("repeating.bin")'
        (out / "repeating.bin").write_bytes(bytes(range(256)) * 128)
    (out / "config.rs").write_text(f'''
global_asm!(".section .text.entry,\\"ax\\"; .global _start; _start: li sp, {stack:#x}; call firmware_main; 1: wfi; j 1b");
const C3: bool = {str(c3).lower()};
const CAP: usize = {capacity};
static CASES: &[&[u8]] = &[{data}];
''')
    (out / "layout.ld").write_text(f'''
ENTRY(_start)
PHDRS {{ exec PT_LOAD FLAGS (5); ram PT_LOAD FLAGS (6); }}
SECTIONS {{
  . = {base:#x};
  .text : {{ KEEP(*(.text.entry)) *(.text .text.*) *(.rodata .rodata.* .srodata .srodata.*) }} :exec
  ASSERT(SIZEOF(.text) <= {0x18000 if c3 else 0x100000}, "image too large")
  . = {arena:#x};
  .arena (NOLOAD) : {{ *(.arena) }} :ram
  .bss (NOLOAD) : {{ *(.bss .bss.* .sbss .sbss.*) }} :ram
  ASSERT(. <= {stack-65536:#x}, "insufficient stack reservation")
  /DISCARD/ : {{ *(.eh_frame*) *(.comment) }}
}}
''')
    rustc = os.environ.get("RUSTC", "rustc")
    cmd = [rustc, "--edition=2024", "--target=riscv32imc-unknown-none-elf", "--crate-type=bin",
           "-Cpanic=abort", "-Ccodegen-units=1", "-Copt-level=s", "-Coverflow-checks=yes",
           "-Clinker=" + os.environ.get("LLD", "ld.lld"), "-Clink-arg=-Tlayout.ld",
           "-Clink-arg=--no-relax", "-o", "firmware.elf", "firmware.rs"]
    if "RUST_SYSROOT" in os.environ:
        cmd.extend(["--sysroot", os.environ["RUST_SYSROOT"]])
    subprocess.run(cmd, cwd=out, check=True)
    return capacity


def checkpoints(out):
    elf = (out / "firmware.elf").read_bytes()
    need(elf[:6] == b"\x7fELF\x01\x01" and struct.unpack_from("<H", elf, 18)[0] == 243,
         "expected little-endian RISC-V ELF32")
    need(struct.unpack_from("<I", elf, 24)[0] == 0x40380000, "unexpected C3 entry")
    symbols = subprocess.check_output(["readelf", "-Ws", out / "firmware.elf"], text=True)
    points = {}
    for name in ("mark_heads", "allocation_exhausted", "oom_wait"):
        [pc] = [int(line.split()[1], 16) for line in symbols.splitlines() if line.endswith(" " + name)]
        points[name] = pc
    table = struct.unpack_from("<I", elf, 28)[0]
    for i in range(struct.unpack_from("<H", elf, 44)[0]):
        kind, offset, va, pa, size, _, flags, _ = struct.unpack_from("<8I", elf, table + 32*i)
        if kind == 1 and flags == 5:
            need(va == pa and all(va <= pc < va + size for pc in points.values()), "bad load range")
            wait = offset + points["oom_wait"] - va
            need(elf[wait:wait+4] == bytes.fromhex("73005010"), "failure wait is not WFI")
            return points
    raise ValueError("no executable segment")


def observe(text, points):
    """Use QEMU pre-states, independently of the UART transcript."""
    blocks = re.split(r"(?m)^\s*pc\s+([0-9a-f]+)\s*$", text)
    pcs = [int(v, 16) for v in blocks[1::2]]
    need(pcs == list(points.values()), "missing or reordered checkpoints")

    def args(block, count):
        return [int(re.search(fr"x{10+i}/a{i}\s+([0-9a-f]+)", block)[1], 16) for i in range(count)]

    slots, width = args(blocks[2], 2)
    start, size, cap = args(blocks[4], 3)
    need((slots, width) == (65536, 4) and size == slots * width, "different heads allocation")
    need((start, cap) == (12, 80 * 1024) and size > cap - start, "different allocation outcome")
    return {"symbols": points, "slots": slots, "item_bytes": width, "aligned_start": start,
            "request": size, "capacity": cap, "reached_wfi": True}


def boot(out, c3):
    qemu = os.environ.get("QEMU", "qemu-system-riscv32")
    machine = ["-M", "esp32c3"] if c3 else ["-M", "virt", "-m", "16M", "-bios", "none"]
    cmd = [qemu, *machine, "-display", "none", "-nic", "none", "-monitor", "none",
           "-serial", "file:uart.txt", "-device", "loader,file=firmware.elf,cpu-num=0"]
    if c3:
        points = checkpoints(out)
        ranges = ",".join(f"{pc:#x}+2" for pc in points.values())
        cmd.extend(["-d", "cpu", "-dfilter", ranges, "-D", "registers.log"])
    uart = out / "uart.txt"
    with subprocess.Popen(cmd, cwd=out, stdin=subprocess.DEVNULL) as proc:
        try:
            deadline = time.monotonic() + 45
            while time.monotonic() < deadline and proc.poll() is None:
                time.sleep(0.05)
                if uart.exists():
                    need(uart.stat().st_size < 200000, "excess UART output")
                    if uart.read_bytes().endswith(b"END\n"):
                        time.sleep(0.04)
                        break
        finally:
            proc.terminate()
            proc.wait(timeout=5)
    registers = observe((out / "registers.log").read_text(), points) if c3 else None
    return uart.read_text().splitlines(), registers


def verify(lines, capacity, c3):
    path = HERE.parent / "interop-linux-x86_64.json"
    need(sha(path) == "a3e0a99f86a9d4b60f33ca5ce681e100fccc3e8e44e2af28244ac1863cab756b",
         "different native reference")
    reference = json.loads(path.read_text())
    need(reference["revision"] == REV, "different native producer")
    cases = CASES if c3 else (*CASES, bytes(range(256)) * 128)
    need(lines[0] == f"HEAP {capacity:08x}" and lines[-1] == "END", "incomplete UART")
    if c3:
        need(lines[-2] == "CASE 01 00 OOM 0000000c 00040000 00014000", "wrong failure")
    rows = lines[1:-2] if c3 else lines[1:-1]
    need(len(rows) == len(cases) * (1 if c3 else 11), "missing execution")
    streams = [hashlib.sha256() for _ in cases]
    used = []
    for number, row in enumerate(rows):
        level, index = divmod(number, len(cases))
        case = cases[index]
        tag, l, i, memory, encoded = row.split()
        need((tag, l, i) == ("CASE", f"{level:02x}", f"{index:02x}"), "unexpected case order")
        used.append(int(memory, 16))
        need(0 < used[-1] <= capacity, "bad arena consumption")
        stream = bytes.fromhex(encoded)
        ref = reference["cases"][index]
        need(ref["input_sha256"] == hashlib.sha256(case).hexdigest(), "wrong native input")
        need(len(stream) == ref["encoded_sizes"][level], "different stream length")
        decoder = zlib.decompressobj()
        need(decoder.decompress(stream) == case and decoder.eof and not decoder.unused_data,
             "failed independent decompression")
        streams[index].update(len(stream).to_bytes(8, "little"))
        streams[index].update(stream)
    if not c3:
        for index, stream in enumerate(streams):
            need(stream.hexdigest() == reference["cases"][index]["streams_sha256"],
                 "stream bytes differ from original Rattle")
    return {"round_trips": len(rows), "input_lengths": list(map(len, cases)),
            "levels": [0] if c3 else list(range(11)), "largest_successful_bump": max(used),
            "compared_all_stream_digests": not c3}


def prepare(out, root, c3):
    out.mkdir(parents=True, exist_ok=False)
    hashes = project(root, out)
    for name in ("compat.rs", "firmware.rs"):
        shutil.copyfile(HERE / name, out / name)
    capacity = compile_image(out, c3)
    lines, registers = boot(out, c3)
    report = verify(lines, capacity, c3)
    report.update(scope="source projection and QEMU execution only", upstream=REV,
                  machine="esp32c3" if c3 else "virt", arena_bytes=capacity,
                  files=len(hashes), checkpoints=registers,
                  compiler=subprocess.check_output([os.environ.get("RUSTC", "rustc"), "--version"],
                                                   text=True).strip(),
                  qemu=subprocess.check_output([os.environ.get("QEMU", "qemu-system-riscv32"),
                                                "--version"], text=True).splitlines()[0],
                  sha256={p.name: sha(p) for p in sorted(out.iterdir()) if p.is_file()})
    body = json.dumps(report, indent=2, sort_keys=True) + "\n"
    (out / "result.json").write_text(body)
    print(body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path, help="pinned upstream rattle/ source directory")
    parser.add_argument("output", type=Path, help="fresh output directory")
    parser.add_argument("--c3", action="store_true")
    options = parser.parse_args()
    prepare(options.output.resolve(), options.workspace.resolve(), options.c3)
