"""Emit reducible witnesses for the Lean RV32IMC step relation."""

import argparse
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "antt-c3-example"))
from image_layout import Layout
from step_trace import step


def render(folder: Path, *, flip_final_x17=False) -> str:
    """Use the trace checker to suggest states, without reading any emulator log.

    The two linked fixtures end with twelve samples. This offset only helps
    the Python predictor find them. Lean reads words from the packed segment
    by computed address and checks the complete list of addresses separately.
    """
    limit = 815
    data = (folder / "firmware.elf").read_bytes()
    _, off, entry, _, length, *_ = struct.unpack_from("<8I", data, 52)
    segment = data[off:off+length]
    layout = Layout(entry, 0, 0, 0, entry + length - 144)
    image = int.from_bytes(segment, "little")
    out = [f"private def memory : Image := ⟨{entry:#x}, {length}, {image:#x}⟩",
           "private theorem packed : image linkedOrigin linkedSegment = memory := rfl"]
    pc, regs = entry, (0,) * 32
    loads, stores = [], []
    read_log, write_log = "[]", "[]"
    for i in range(limit + 1):
        bank = sum(v << (32 * j) for j, v in enumerate(regs))
        if i == limit and flip_final_x17:
            bank ^= 1 << (32 * 17)
        out.append(f"private def s{i} : State := ⟨{pc:#x}, {bank:#x}, {read_log}, {write_log}⟩")
        if i:
            out.append(f"private theorem t{i} : Runs memory s{i-1} s{i} 1 := .one rfl")
        if i == limit:
            break
        nl, ns = len(loads), len(stores)
        pc, regs = step(pc, regs, segment, loads, stores, layout)
        if len(loads) != nl:
            out.append(f"private def l{i} := {loads[-1]} :: ({read_log} : List Nat)")
            read_log = f"l{i}"
        if len(stores) != ns:
            out.append(f"private def w{i} := {stores[-1]} :: ({write_log} : List (Nat × Nat))")
            write_log = f"w{i}"

    def join(lo, hi):
        if hi - lo == 1:
            return f"t{hi}"
        mid = (lo + hi) // 2
        return f"(Runs.join {join(lo, mid)} {join(mid, hi)})"

    out.append(f"private theorem joined : Runs memory (start linkedOrigin) s{limit} {limit} := {join(0, limit)}")
    text = (HERE / "StepProof.lean").read_text()
    marker = "-- Insert the untrusted state witnesses and reduction proofs here."
    if text.count(marker) != 1:
        raise ValueError("missing unique step witness marker")
    return text.replace(marker, "\n".join(out))


def reject(folder: Path) -> None:
    """A corrupted register must fail at transition 815, even with correct UART."""
    text = render(folder, flip_final_x17=True)
    line, = [i for i, row in enumerate(text.splitlines(), 1)
             if row.startswith("private theorem t815 :")]
    with TemporaryDirectory() as tmp:
        Path(tmp, "Changed.lean").write_text(text)
        result = subprocess.run([os.environ.get("LEAN", "lean"), "-j1", "-s", "65536", "Changed.lean"],
                                cwd=tmp, env={**os.environ, "LEAN_PATH": str(folder.resolve())},
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
    errors = re.findall(r"^Changed\.lean:(\d+):\d+: error", result.stdout, re.MULTILINE)
    if result.returncode != 1 or errors != [str(line)] or "rfl" not in result.stdout:
        raise ValueError("expected failed final register proof at t815: " + result.stdout[:1500])
    print("Rejected flipped x17 at transition 815")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    (args.folder / "StepProof.lean").write_text(render(args.folder))
