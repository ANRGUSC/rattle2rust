"""Rebuild the C3 projection, capture instruction pre-states and certify the OOM path in Lean."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import time

from lower import HERE, need, project, sha
from run import checkpoints, compile_image, verify


BASE = 0x40380000
TEXT_HASH = "17ed370f9fba44f056809d6e3a43471d2270f51e6b03d3a68fb5c883454c9976"
CODE = [(0x12, 6), (0x44D2, 18), (0x14A, 28), (0x2BC0, 64), (0x9D48, 2),
        (0x8F86, 248), (0x1A8, 86)]
DATA = [(0xB598, 16), (0xB6D4, 4), (0xC53C, 5)]
MESSAGE = b"OOM 0000000c 00040000 00014000\nEND\n"


def load(out):
    expected = json.loads((HERE / "observed/esp32c3.json").read_text())
    for name in ("codec.rs", "sources.json", "config.rs", "compat.rs", "firmware.rs", "layout.ld"):
        need(sha(out / name) == expected["sha256"][name], f"different {name}")
    need(checkpoints(out) == expected["checkpoints"]["symbols"], "different checkpoint addresses")
    elf = (out / "firmware.elf").read_bytes()
    ph = struct.unpack_from("<I", elf, 28)[0]
    length, count = struct.unpack_from("<HH", elf, 42)
    need(length == 32, "invalid program header")
    loads = [struct.unpack_from("<8I", elf, ph + 32*i) for i in range(count)
             if struct.unpack_from("<I", elf, ph + 32*i)[0] == 1]
    text, ram = loads
    need(text[2:7] == (BASE, BASE, 0xC72D, 0xC72D, 5), "unexpected text layout")
    need(ram[2:7] == (0x3FC98000, 0x3FC98000, 0, 0x14004, 6), "unexpected arena layout")
    image = elf[text[1]:text[1] + text[4]]
    need(hashlib.sha256(image).hexdigest() == TEXT_HASH, "changed loaded image")
    return image


def trace(out):
    ranges = ",".join(f"{BASE + offset:#x}+{size}" for offset, size in CODE)
    args = [os.environ.get("QEMU", "qemu-system-riscv32"), "-M", "esp32c3",
            "-display", "none", "-nic", "none", "-monitor", "none", "-serial", "file:uart.txt",
            "-device", "loader,file=firmware.elf,cpu-num=0", "-accel", "tcg,one-insn-per-tb=on",
            "-d", "cpu,exec,nochain", "-dfilter", ranges, "-D", "instructions.log"]
    uart, log = out / "uart.txt", out / "instructions.log"
    with subprocess.Popen(args, cwd=out, stdin=subprocess.DEVNULL) as proc:
        try:
            deadline = time.monotonic() + 30
            while time.monotonic() < deadline and proc.poll() is None:
                time.sleep(0.05)
                if log.exists():
                    need(log.stat().st_size < 8 << 20, "oversized trace")
                if uart.exists() and uart.read_bytes().endswith(MESSAGE):
                    time.sleep(0.05)
                    break
        finally:
            proc.terminate()
            proc.wait(timeout=5)
    verify(uart.read_text().splitlines(), 81920, True)
    need(uart.read_bytes().endswith(MESSAGE), "wrong failure suffix")
    return log.read_text()


def frames(text):
    rows = []
    for block in re.split(r"(?m)^Trace \d+: ", text)[1:]:
        head = re.match(r"[^\n]*?\[[^/]+/([0-9a-f]+)/", block)
        pc = re.search(r"(?m)^ pc\s+([0-9a-f]+)$", block)
        need(head and pc and int(head[1], 16) == int(pc[1], 16), "inconsistent QEMU PC")
        address = int(pc[1], 16)
        if address != BASE + 0x12 and not rows:
            continue
        entries = re.findall(r"\bx(\d+)/\w+\s+([0-9a-f]{8})\b", block)
        need([int(i) for i, _ in entries] == list(range(32)), "missing register")
        regs = [int(value, 16) for _, value in entries]
        rows.append((address, regs))
    need(len(rows) == 322 and rows[-1][0] == BASE + 0x14, "missing instruction or wait")
    return rows


def states(rows, image):
    """Propose scratch and UART witnesses. Lean re-decodes every instruction, including stores."""
    stack, valid, uart = 0, 0, 1
    for pc, r in rows:
        bank = sum(value << (32*i) for i, value in enumerate(r))
        yield pc, bank, stack, valid, uart
        x = struct.unpack_from("<H", image, pc - BASE)[0]
        if x & 0xE003 == 0xC002:  # C.SWSP
            address = r[2] + ((x >> 9) & 15)*4 + ((x >> 7) & 3)*64
            need(0x3FCBD6F0 <= address < 0x3FCBD760, "stack outside scratch")
            i = (address - 0x3FCBD6F0) // 4
            stack = (stack & ~(0xffffffff << (32*i))) | r[(x >> 2) & 31] << (32*i)
            valid |= 1 << i
        elif x & 0xE003 == 0xC000:  # C.SW
            uart = uart * 256 + r[8 + ((x >> 2) & 7)]


def generate(image, rows):
    output = [(HERE / "FailureMachine.lean").read_text(), "namespace ZlibFailure",
              "set_option maxRecDepth 8192", "set_option maxHeartbeats 2000000",
              "def loaded (p n : Nat) : Option Nat :="]
    for offset, size in CODE + DATA:
        data = int.from_bytes(image[offset:offset+size], "little")
        start = BASE + offset
        output.append(f"  if {start:#x} ≤ p && p + n ≤ {start+size:#x} then\n"
                      f"    some (field {data:#x} (8*(p-{start:#x})) (8*n)) else")
    output.append("  none")
    for i, state in enumerate(states(rows, image)):
        output.append(f"def s{i} : S := ⟨" + ", ".join(hex(x) for x in state) + "⟩")
        if i:
            output.append(f"theorem t{i} : Runs loaded 11 s{i-1} s{i} 1 := .one rfl")

    def join(lo, hi):
        if hi - lo == 1:
            return f"t{hi}"
        mid = (lo + hi) // 2
        return f"(Runs.join {join(lo, mid)} {join(mid, hi)})"

    for start, end in [(0, 43), (43, 60), (60, 64), (64, 321)]:
        output.append(f"theorem path{start} : Runs loaded 11 s{start} s{end} {end-start} := {join(start, end)}")
    # Alter exactly one byte of the BLTU displacement and one immutable data byte.
    for name, offset in (("wrongBranch", 0x8FBF), ("wrongLetter", 0xB6D4)):
        region, length = next((lo, n) for lo, n in CODE + DATA if lo <= offset < lo+n)
        body = bytearray(image[region:region+length])
        body[offset - region] ^= 1
        start = BASE + region
        output.append(f"def {name} (p n : Nat) : Option Nat :=\n"
                      f"  if {start:#x} ≤ p && p + n ≤ {start+length:#x} then\n"
                      f"    some (field {int.from_bytes(body, 'little'):#x} (8*(p-{start:#x})) (8*n))\n"
                      f"  else loaded p n")
    output.append(f"""
theorem failure :
    s0.pc = 0x40380012 ∧ reg s0 10 = 65536 ∧ reg s0 11 = 4 ∧
    Runs loaded 11 s0 s43 43 ∧ s43.pc = 0x40388f86 ∧
    reg s43 10 = 4 ∧ reg s43 11 = 262144 ∧
    Runs loaded 11 s43 s60 17 ∧ s60.pc = 0x40388fbe ∧
    reg s60 13 = 81908 ∧ reg s60 11 = 262144 ∧
    Runs loaded 11 s60 s64 4 ∧ s64.pc = 0x4038900a ∧
    reg s64 10 = 12 ∧ reg s64 11 = 262144 ∧ reg s64 12 = 81920 ∧ s64.uart = 1 ∧
    Runs loaded 11 s64 s321 257 ∧ s321.pc = 0x40380014 ∧
    loaded s321.pc 4 = some 0x10500073 ∧ s321.uart = 0x01{MESSAGE.hex()} :=
  ⟨rfl, rfl, rfl, path0, rfl, rfl, rfl, path43, rfl, rfl, rfl,
   path60, rfl, rfl, rfl, rfl, rfl, path64, rfl, rfl, rfl⟩

theorem changed_cursor : step loaded 12 s44 ≠ some s45 := by
  intro h
  have bad := congrArg (Option.map (fun s : S => reg s 13)) h
  exact (by decide +kernel : some (12 : Nat) ≠ some 11) bad

theorem changed_branch : step wrongBranch 11 s60 ≠ some s61 := by
  intro h
  have bad := congrArg (Option.map S.pc) h
  exact (by decide +kernel : some (0x40388ffe : Nat) ≠ some 0x40389000) bad

theorem changed_letter : step wrongLetter 11 s76 ≠ some s77 := by
  intro h
  have bad := congrArg (Option.map (fun s : S => reg s 14)) h
  exact (by decide +kernel : some (78 : Nat) ≠ some 79) bad

theorem changed_final_register :
    step loaded 11 s320 ≠ some {{s321 with regs := put s321.regs 17 0x2aaa81}} := by
  intro h
  have bad := congrArg (Option.map (fun s : S => reg s 17)) h
  exact (by decide +kernel : some (0x2aaa80 : Nat) ≠ some 0x2aaa81) bad

#print axioms failure
#print axioms changed_cursor
#print axioms changed_branch
#print axioms changed_letter
#print axioms changed_final_register
end ZlibFailure
""")
    return "\n".join(output)


def certify(root, out):
    out.mkdir(parents=True, exist_ok=False)
    inputs = project(root, out)
    for name in ("firmware.rs", "compat.rs"):
        shutil.copyfile(HERE / name, out / name)
    need(compile_image(out, True) == 81920, "different arena")
    image = load(out)
    rows = frames(trace(out))
    # The three checkpoints must also match the previous coarse observation.
    captured = (HERE / "observed/registers.txt").read_text()
    points = re.split(r"(?m)^ pc\s+([a-f0-9]+)$", captured)
    need(len(points) == 7, "incomplete checkpoint file")
    for n, index in enumerate((0, 64, 321)):
        saved = [int(x, 16) for x in re.findall(r"\bx\d+/\w+\s+([0-9a-f]{8})\b", points[2*n+2])]
        need(rows[index] == (int(points[2*n+1], 16), saved), f"checkpoint {index} differs")
    need(load(out) == image, "loaded bytes changed")
    (out / "Failure.lean").write_text(generate(image, rows))
    lean = os.environ.get("LEAN", "lean")
    check = subprocess.run([lean, "-j1", "-s", "65536", "Failure.lean"], cwd=out, timeout=180,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (out / "audit.txt").write_text(check.stdout)
    print(check.stdout)
    proofs = ["failure", "changed_cursor", "changed_branch", "changed_letter", "changed_final_register"]
    need(check.returncode == 0 and check.stdout.splitlines() ==
         [f"'ZlibFailure.{name}' does not depend on any axioms" for name in proofs], "Lean audit failed")
    report = {
        "scope": "recorded mark_heads state with cursor 11 through arrival at linked WFI",
        "source_files": len(inputs), "loaded_sha256": TEXT_HASH, "proofs": proofs,
        "transitions": len(rows)-1, "distinct_pcs": len({pc for pc, _ in rows}),
        "register_observations": 32 * len(rows), "uart_stores": len(MESSAGE),
        "failure_output": MESSAGE.decode(),
        "sha256": {name: sha(out / name) for name in
                   ("sources.json", "codec.rs", "firmware.elf", "Failure.lean", "audit.txt", "uart.txt")},
    }
    text = json.dumps(report, indent=2) + "\n"
    (out / "machine.json").write_text(text)
    print(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path, help="pinned upstream rattle/ source directory")
    parser.add_argument("output", type=Path, help="fresh output directory")
    ns = parser.parse_args()
    certify(ns.workspace.resolve(), ns.output.resolve())
