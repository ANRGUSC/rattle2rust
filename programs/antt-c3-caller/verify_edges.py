#!/usr/bin/env python3
"""Bind the ShapeEdges theorems to the two caller windows in the freshly linked ELF."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from shape_replay import NEEDED, binary, digest
from call_image import CALLEES, extract_calls
from call_cases import replay

HERE = Path(__file__).resolve().parent
GOALS = {"bucket_size", "alone_selected", "alone_excluded", "alone_empty", "empty_guard", "excluded_guard",
         "first_call", "capacity_reject", "stale_guard", "words_below_return", "words_abi",
         "words_zero", "words_outside", "alone_stale", "closed_guards", "closed_calls",
         "words_bounds_panic", "alone_key_panic", "guarded_execution", "guarded_edge",
         "loaded_execution", "parted_execution", "loaded_edge", "parted_edge"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def literal(source, name):
    hits = re.findall(rf"^def {name} : List Nat := \[([^\]]+)\]", source, re.M)
    if len(hits) != 1:
        raise ValueError(f"missing or ambiguous Lean literal {name}")
    return bytes(int(x.strip(), 0) for x in hits[0].split(",") if x.strip())


def check_windows(data, symbols, edges, caller):
    if symbols["is_pair"][0] != 0x40380D7E:
        raise ValueError("is_pair entry moved")
    if symbols["lower_row"][:2] != (0x40381F1E, 10):
        raise ValueError("lower_row moved or resized")
    windows = [
        ("was_loaded_alone", 0x4038175E, 40, literal(edges, "loaded")),
        ("is_parted", 0x403812B2, 46, literal(edges, "parted")),
        ("lower_row", 0x40381F1E, 10, literal(caller, "code")[24:]),
    ]
    evidence = {}
    for name, pc, size, expected in windows:
        base, length, start = symbols[name]
        if not (base <= pc and pc + size <= base + length):
            raise ValueError(f"proof window outside {name}")
        offset = start + pc - base
        if len(expected) != size or data[offset:offset + size] != expected:
            raise ValueError(f"{name} bytes differ from Lean")
        evidence[name] = dict(pc=hex(pc), bytes=size, sha256=digest(expected))
    for name, pc in [("was_loaded_alone", 0x40381716), ("is_parted", 0x403812E0)]:
        base, length, _ = symbols[name]
        if not base <= pc < base + length:
            raise ValueError(f"rejection target outside {name}")
    return evidence


def check_guard(data, symbols, guard):
    if symbols["words_below"][0] != 0x403800C4 or symbols["was_loaded_alone"][0] != 0x40381494:
        raise ValueError("ABI call target moved")
    base, length, start = symbols["is_parted"]
    pc = 0x40381282
    raw = literal(guard, "prefixBytes")
    if len(raw) != 48 or not base <= pc < pc + len(raw) <= base + length:
        raise ValueError("guard outside is_parted")
    offset = start + pc - base
    if data[offset:offset + len(raw)] != raw:
        raise ValueError("capacity guard bytes differ from Lean")
    return dict(pc=hex(pc), bytes=len(raw), sha256=digest(raw))


def audit(text):
    seen = set()
    for name, body in re.findall(
        r"'ShapeEdges\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        text,
    ):
        found = {a.strip() for a in body.split(",") if a.strip()}
        if name in seen or found - ALLOWED:
            raise ValueError(f"unexpected kernel audit for {name}: {found}")
        seen.add(name)
    if "Checked guard agreement references" not in text:
        raise ValueError("missing guard agreement audit")
    if seen != GOALS:
        raise ValueError(f"missing or unexpected kernel verdicts: {seen ^ GOALS}")


def main(elf, lean):
    out = elf.resolve().parent
    for file in ("edges.json", "edges.audit", "Edges.olean", "Guard.olean", "CallImage.olean",
                 "Calls.olean", "CallCases.olean", "Closed.olean", "Agreement.olean", "Returns.olean",
                 "Words.olean", "Lookup.olean", "FirstCall.olean"):
        (out / file).unlink(missing_ok=True)
    caller = (HERE / "Caller.lean").read_text()
    edges = (HERE / "Edges.lean").read_text()
    guard = (HERE / "Guard.lean").read_text()
    data, symbols = binary(elf, NEEDED | set(CALLEES) | {"panic", "panic_bounds_check"})
    panic = {"panic": 0x40381ace, "panic_bounds_check": 0x40381a92}
    if any(symbols[k][0] != pc for k, pc in panic.items()):
        raise ValueError("panic entry moved")
    image, callees = extract_calls(data, symbols)
    # Exercise the whole-function gates independently of the caller windows.
    for name in CALLEES:
        _, _, start = symbols[name]
        variant = bytearray(data)
        variant[start] ^= 0x10
        try:
            extract_calls(variant, symbols)
        except ValueError as exc:
            if str(exc) != f"unexpected linked body for {name}":
                raise
        else:
            raise ValueError(f"altered {name} body passed")
    windows = check_windows(data, symbols, edges, caller)
    # Each mutant preserves the complete helper. A helper-only check would pass.
    for name in ("was_loaded_alone", "is_parted"):
        base, _, offset = symbols[name]
        changed = bytearray(data)
        changed[offset + int(windows[name]["pc"], 16) - base + 1] ^= 0x20
        try:
            check_windows(changed, symbols, edges, caller)
        except ValueError as exc:
            if str(exc) != f"{name} bytes differ from Lean":
                raise
        else:
            raise ValueError(f"altered {name} window passed")
    windows["is_parted_guard"] = check_guard(data, symbols, guard)
    changed = bytearray(data)
    base, _, start = symbols["is_parted"]
    changed[start + 0x40381286 - base + 2] ^= 0x10  # SRLI 21 -> SRLI 20
    try:
        check_guard(changed, symbols, guard)
    except ValueError as exc:
        if str(exc) != "capacity guard bytes differ from Lean":
            raise
    else:
        raise ValueError("altered capacity guard passed")
    cases, checked_calls = replay(data, symbols, elf, os.environ.get("QEMU", "qemu-system-riscv32"))
    verdicts = []
    env = {**os.environ, "LEAN_PATH": str(out)}
    for name, src in (("Caller", caller), ("Edges", edges), ("Guard", guard),
                      ("CallImage", image), ("Calls", (HERE / "Calls.lean").read_text()),
                      ("CallCases", cases), ("Closed", (HERE / "Closed.lean").read_text()),
                      ("Agreement", (HERE / "Agreement.lean").read_text()),
                      ("Returns", (HERE / "Returns.lean").read_text()),
                      ("Words", (HERE / "Words.lean").read_text()),
                      ("Lookup", (HERE / "Lookup.lean").read_text()),
                      ("FirstCall", (HERE / "FirstCall.lean").read_text())):
        (out / f"{name}.lean").write_text(src)
        checked = subprocess.run(
            [lean, "-j1", "-s", "65536", "-o", f"{name}.olean", f"{name}.lean"], cwd=out, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        if checked.returncode:
            raise RuntimeError(checked.stdout)
        if name != "Caller":
            verdicts.append(checked.stdout)
    (out / "edges.audit").write_text("".join(verdicts))
    audit("".join(verdicts))
    summary = dict(elf_sha256=digest(data), windows=windows, goals=sorted(GOALS),
                   checked_calls=checked_calls, callee_bodies=callees, callee_mutants_rejected=len(CALLEES),
                   panic_entries={k: hex(v) for k, v in panic.items()},
                   pair_entry=hex(symbols["is_pair"][0]), caller_mutants_rejected=3,
                   abstract_calls={n: hex(symbols[n][0]) for n in ("words_below", "was_loaded_alone")})
    (out / "edges.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ShapeEdges: 144 linked bytes across two callers and lower_row, "
          "first call and first bucket check proved, two callee panic witnesses, "
          "20 closed guard traversals and 11 rejected mutations.")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2])
