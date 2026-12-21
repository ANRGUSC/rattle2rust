#!/usr/bin/env python3
"""Prove the loop on a fresh output directory produced by check.py."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

from firmware import HERE, READINGS, START, oracle, window

GOALS = {
    "LoopImage": [],
    "BootImage": [],
    "LoopData": [],
    "LoopCore": ["Loop.head", "Loop.control", "Loop.setup"],
    "UART": ["uart_bytes", "uart_execution", "uart_preserves", "uart_stores", "uart_line"],
    "Loop": ["Loop.compiled", "Loop.implements_stream", "Loop.fixed_buffer"],
    "LoopWindow": ["Window.loop_safe", "Window.loop_first_overflow"],
    "Linked": ["Loop.buffer_layout", "Loop.exact_uart", "Loop.linked_execution"],
    "Boot": ["Loop.boot_bytes", "Loop.stack_region", "Loop.stack_layout", "Loop.boot_execution"],
}


def generate(out, report):
    data = (out / "firmware.elf").read_bytes()
    evidence = report["firmware"]
    if evidence["elf_sha256"] != hashlib.sha256(data).hexdigest():
        raise ValueError("different ELF from the emulator run")
    pc, start, body = window(data, "firmware_main")
    if (pc, len(body)) != (0x40380012, 358):
        raise ValueError("firmware_main layout changed")
    values = []
    for name, expected in (("r2r_weighted", 0x4038017C), ("r2r_advance", 0x40380178)):
        addr, _, code = window(data, name)
        if addr != expected:
            raise ValueError(f"{name} moved")
        values.append(list(code))
    image_source = (out / "Image.lean").read_text().splitlines()
    for i, key in enumerate(("weightCode", "advanceCode")):
        if image_source[i] != f"def {key} : List Nat := {values[i]}":
            raise ValueError(f"{key} no longer matches linked bytes")
    # The same unique load segment accepted by window() must contain
    # every byte of the 12 little-endian triples starting at 0x40380184.
    ph = struct.unpack_from("<I", data, 28)[0]
    pn = struct.unpack_from("<H", data, 44)[0]
    segments = [struct.unpack_from("<8I", data, ph + i * 32) for i in range(pn)]
    seg, = [s for s in segments if s[0] == 1]
    base = 0x40380184
    if not (seg[2] <= base and base + 144 <= seg[2] + seg[4]):
        raise ValueError("reading buffer outside the loaded image")
    offset = start + base - pc
    words = struct.unpack_from("<36I", data, offset)
    rows = evidence["observations"]
    if len(READINGS) != 12 or START != 0xFFFFFFFA or rows != oracle():
        raise ValueError("unexpected emulator report or test vector")
    readings = ", ".join(f"⟨{a}, {b}, {c}⟩" for a, b, c in READINGS)
    uart = "".join(f"SUM {n:08x}\n" for n in rows).encode("ascii")
    entry = struct.unpack_from("<I", data, 24)[0]
    if seg[2] != 0x40380000 or entry != seg[2]:
        raise ValueError("unexpected ELF entry")
    code = data[seg[1]:seg[1]+12]
    (out / "BootImage.lean").write_text(f"def entryCode : List Nat := {list(code)}\n")
    (out / "LoopImage.lean").write_text(f"def mainCode : List Nat := {list(body)}\n")
    (out / "LoopData.lean").write_text(
        "import Stream\nnamespace Weighted.Loop\n"
        f"def linkedWords : List Word := {list(words)}\n"
        f"def fixture : List Reading := [{readings}]\n"
        f"def observed : List Word := {list(uart)}\n"
        f"def observedTotal : Word := {rows[-1]}\nend Weighted.Loop\n")
    return dict(elf_sha256=evidence["elf_sha256"], main_loop_bytes=300,
                leaf_bytes=sum(map(len, values)), readings=len(rows),
                loop_uart_stores=len(uart), uart_stores=len(uart)+4, final_total=rows[-1],
                entry_bytes=12, main_through_wfi_bytes=356, wfi_pc="0x40380172",
                stack_stores=12)


def verify(out):
    out = out.resolve()
    result = out / "loop.json"
    result.unlink(missing_ok=True)
    report = json.loads((out / "report.json").read_text())
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if version != report["lean"] or "version 4.37.1," not in version:
        raise ValueError("requires the same Lean 4.37.1 toolchain as check.py")
    summary = generate(out, report)
    audits = {}
    for module, goals in GOALS.items():
        src = module + ".lean"
        if (HERE / src).is_file():
            shutil.copyfile(HERE / src, out / src)
        artifact = module + ".olean"
        (out / artifact).unlink(missing_ok=True)
        proc = subprocess.run([lean, "-j1", "-s", "65536", "-o", artifact, src], cwd=out,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                              env={**os.environ, "LEAN_PATH": str(out)}, timeout=600)
        (out / (module + ".audit")).write_text(proc.stdout)
        if proc.returncode:
            raise RuntimeError(proc.stdout)
        verdicts = {}
        for name, deps in re.findall(
                r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                proc.stdout):
            found = {x.strip() for x in deps.split(",") if x.strip()}
            if name in verdicts or found - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(f"unexpected axiom audit for {name}: {found}")
            verdicts[name] = sorted(found)
        if set(verdicts) != {"Weighted." + g for g in goals}:
            raise ValueError(f"unexpected {module} verdicts: {verdicts}")
        if module == "Linked" and "Checked compiled loop references" not in proc.stdout:
            raise ValueError("missing loop proof dependency audit")
        audits.update(verdicts)
    summary["audits"] = audits
    result.write_text(json.dumps(summary, indent=2) + "\n")
    print("Verified entry to first WFI, including 300 loop bytes, two linked leaves, "
          "12 readings and 160 UART stores.")
    return summary


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
