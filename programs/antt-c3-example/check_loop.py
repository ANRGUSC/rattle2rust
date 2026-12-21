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

from image_layout import linked_layout
from firmware import HERE, READINGS, START, oracle, window

GOALS = {
    "Predicates": [],
    "LoopImage": [],
    "BootImage": [],
    "LoopData": [],
    "LoopCore": ["Loop.head", "Loop.control", "Loop.setup"],
    "UART": ["uart_bytes", "uart_execution", "uart_preserves", "uart_stores", "uart_line"],
    "Loop": ["Loop.compiled", "Loop.implements_stream", "Loop.fixed_buffer"],
    "LoopWindow": ["Window.loop_safe", "Window.loop_first_overflow"],
    "Linked": ["Loop.buffer_layout", "Loop.exact_uart", "Loop.linked_execution"],
    "Boot": ["Loop.boot_bytes", "Loop.stack_region", "Loop.stack_layout", "Loop.boot_execution"],
    "Loaded": ["Loop.loaded_regions", "Loop.certified_boot", "Loop.reject_mutant"],
    "Sensor": ["Loop.weighted_return", "Loop.advance_return", "Loop.weighted_iff", "Loop.advance_iff", "Loop.update_eq",
               "Loop.specification_eq", "Loop.empty_input", "Loop.split_input", "Loop.exact_input",
               "Loop.source_loop", "Loop.source_boot"],
}


def checked_image(data, evidence):
    if evidence["elf_sha256"] != hashlib.sha256(data).hexdigest():
        raise ValueError("different ELF from the emulator run")
    layout, segment = linked_layout(data, READINGS, window)
    if (layout.document() != evidence["layout"]
            or hashlib.sha256(segment).hexdigest() != evidence["image_sha256"]):
        raise ValueError("different loaded regions from the emulator replay")
    return layout, segment


def reject_swap(other, evidence):
    """Require both the file and its loaded regions to match the emulator run."""
    data = (other / "firmware.elf").read_bytes()
    updated = dict(evidence, elf_sha256=hashlib.sha256(data).hexdigest())
    for claim, reason in (
            (evidence, "different ELF from the emulator run"),
            (updated, "different loaded regions from the emulator replay")):
        try:
            checked_image(data, claim)
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError("accepted a swapped ELF")


def generate(out, report):
    data = (out / "firmware.elf").read_bytes()
    evidence = report["firmware"]
    layout, segment = checked_image(data, evidence)
    _, _, body = window(data, "firmware_main")
    values = [list(window(data, name)[2]) for name in ("r2r_weighted", "r2r_advance")]
    image_source = (out / "Image.lean").read_text().splitlines()
    for i, key in enumerate(("weightCode", "advanceCode")):
        if image_source[i] != f"def {key} : List Nat := {values[i]}":
            raise ValueError(f"{key} no longer matches linked bytes")
    words = struct.unpack_from("<36I", segment, layout.samples - layout.entry)
    rows = evidence["observations"]
    if len(READINGS) != 12 or START != 0xFFFFFFFA or rows != oracle():
        raise ValueError("unexpected emulator report or test vector")
    readings = ", ".join(f"⟨{a}, {b}, {c}⟩" for a, b, c in READINGS)
    uart = "".join(f"SUM {n:08x}\n" for n in rows).encode("ascii")
    altered = (out / "lost-left.elf").read_bytes()
    other, changed = linked_layout(altered, READINGS, window)
    if layout != other:
        raise ValueError("mutation changed placement")
    (out / "BootImage.lean").write_text(
        f"def entryCode : List Nat := {list(segment[:12])}\n"
        f"def linkedSegment : List Nat := {list(segment)}\n"
        f"def changedSegment : List Nat := {list(changed)}\n")
    (out / "LoopImage.lean").write_text(layout.lean() + f"def mainCode : List Nat := {list(body)}\n")
    (out / "LoopData.lean").write_text(
        "import Stream\nnamespace Weighted.Loop\n"
        f"def linkedWords : List Word := {list(words)}\n"
        f"def fixture : List Reading := [{readings}]\n"
        f"def observed : List Word := {list(uart)}\n"
        f"def observedTotal : Word := {rows[-1]}\nend Weighted.Loop\n")
    return dict(elf_sha256=evidence["elf_sha256"], main_loop_bytes=300,
                leaf_bytes=sum(map(len, values)), readings=len(rows),
                loop_uart_stores=len(uart), uart_stores=len(uart)+4, final_total=rows[-1],
                entry_bytes=12, main_through_wfi_bytes=356, wfi_pc=hex(layout.wait),
                layout=layout.document(), image_sha256=evidence["image_sha256"],
                stack_stores=12)


def check_layout(out, summary, lean):
    audits = {}
    sensor = HERE.parent / "antt-sensor"
    shutil.copyfile(sensor / "Sensor.lean", out / "Sensor.lean")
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
        if module == "Sensor" and "Verified sensor contract dependencies" not in proc.stdout:
            raise ValueError("missing contract proof dependencies")
        if module == "Linked" and "Checked compiled loop references" not in proc.stdout:
            raise ValueError("missing loop proof dependency audit")
        if module == "Loaded" and "Checked loaded image proof references" not in proc.stdout:
            raise ValueError("missing loaded image dependency audit")
        audits.update(verdicts)
    summary["audits"] = audits
    return summary


def verify(out):
    out = out.resolve()
    result = out / "loop.json"
    result.unlink(missing_ok=True)
    report = json.loads((out / "report.json").read_text())
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if version != report["lean"] or "version 4.37.1," not in version:
        raise ValueError("requires the same Lean 4.37.1 toolchain as check.py")
    sensor = HERE.parent / "antt-sensor"
    sys.path.insert(0, str(HERE.parents[1]))
    sys.path.insert(0, str(sensor))
    from sensor_contracts import SOURCE, lower
    from r2r.rust import rust
    source = SOURCE.read_bytes()
    bodies, predicates = lower(source.decode("utf8"), (HERE / "kernel.rt").read_text())
    for root, fw in [(out, report["firmware"]), (out / "relocated", report["firmware"]["relocated"])]:
        meta = json.loads((root / "sensor.json").read_text())
        if (meta["source_sha256"] != hashlib.sha256(source).hexdigest()
                or meta["source_sha256"] != fw["contract_sha256"]
                or meta["predicates_sha256"] != hashlib.sha256(predicates.encode()).hexdigest()
                or (root / "Predicates.lean").read_text() != predicates
                or (root / "kernel.rs").read_text() != rust(bodies)
                or hashlib.sha256((root / "kernel.rs").read_bytes()).hexdigest() != fw["rust_sha256"]):
            raise ValueError("stale sensor source, generated predicate or Rust body")
    first = generate(out, report)
    shifted = out / "relocated"
    # Source and leaf proofs apply to both placements. The generated parsed
    # expressions and instruction bytes must agree before reusing these modules.
    if (shifted / "Parsed.lean").read_bytes() != (out / "Parsed.lean").read_bytes():
        raise ValueError("translated expressions changed across placements")
    for name in ("Image", "Parsed", "Source", "Stream", "Machine", "Window"):
        for ext in (".olean", ".lean"):
            shutil.copyfile(out / (name + ext), shifted / (name + ext))
    second = generate(shifted, {"firmware": report["firmware"]["relocated"]})
    if (first["image_sha256"] == second["image_sha256"]
            or any(first["layout"][k] == v for k, v in second["layout"].items())):
        raise ValueError("the two linked placements must differ")
    reject_swap(shifted, report["firmware"])
    reject_swap(out, report["firmware"]["relocated"])
    summary = check_layout(out, first, lean)
    summary["swapped_elf_rejected"] = True
    summary["swapped_regions_rejected"] = True
    summary["relocated"] = check_layout(shifted, second, lean)
    if summary["audits"] != summary["relocated"]["audits"]:
        raise ValueError("theorem audit changed across layouts")
    result.write_text(json.dumps(summary, indent=2) + "\n")
    print("Verified both linked layouts from entry to first WFI, including 300 loop bytes, "
          "two linked leaves, 12 readings and 160 UART stores per image.")
    return summary


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
