"""Replay the machine theorem offline in a fresh directory, ignoring shipped oleans."""
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

from receipt import EXAMPLE, detached, digest, reconstruct, require
from check import compile_lean
from check_loop import verify
from firmware import READINGS, calls, oracle, translate, window
from image_layout import linked_layout
from step_trace import cross_check


def check_observations(run):
    """Reconstruct the single-bit control and replay all four register traces."""
    primary = json.loads((run / "report.json").read_bytes())["firmware"]
    for root, report in ((run, primary), (run / "relocated", primary["relocated"])):
        firmware = root / "firmware.elf"
        mutant = root / "lost-left.elf"
        data = firmware.read_bytes()
        layout, _ = linked_layout(data, READINGS, window)
        _, offset, _ = window(data, "r2r_weighted")
        altered = bytearray(data)
        altered[offset + 1] ^= 0x10
        require(mutant.read_bytes() == altered, "different channel mutation")
        for image, prefix in ((firmware, ""), (mutant, "mutation_")):
            rows = oracle(mutant=bool(prefix))
            require(rows == report[prefix + "observations"], "different readings")
            uart = ("".join(f"SUM {v:08x}\n" for v in rows) + "END\n").encode("ascii")
            actual = image.with_suffix(".uart").read_bytes()
            require(actual.removeprefix(b"Not initializing SPI Flash\n") == uart,
                    "different UART bytes")
            require(cross_check(image, rows, layout) == report[prefix + "steps"],
                    "different transition report")
            observed = calls(image, mutant=bool(prefix))
            require(json.loads(json.dumps(observed)) == report[prefix + "calls"],
                    "different calling convention trace")


def stage(run, root):
    # Never execute a Lean file supplied by a run except the pinned translation.
    # Generate every other module from current sources and extracted image bytes.
    reconstruct(run)
    check_observations(run)
    for suffix in ("", "relocated"):
        dst = root / suffix
        dst.mkdir(exist_ok=True)
        for filename in ("firmware.elf", "lost-left.elf"):
            shutil.copyfile(run / suffix / filename, dst / filename)
        os.chdir(dst)
        translate()
    os.chdir(root)
    for name in ("report.json", "Source.lean"):
        shutil.copyfile(run / name, root / name)
    require(digest(root / "Source.lean") ==
            "82d3bb48320725fa9306cffbbc6b63b10e8fa1fce83c682bb3dcff90d17c3c00",
            "unexpected arithmetic translation")
    for name in ("Machine.lean", "Stream.lean", "Window.lean"):
        shutil.copyfile(EXAMPLE / name, root / name)
    data, altered = (Path(f + ".elf").read_bytes() for f in ("firmware", "lost-left"))
    symbols = {"weightCode": window(data, "r2r_weighted")[2],
               "advanceCode": window(data, "r2r_advance")[2],
               "changed": window(altered, "r2r_weighted")[2]}
    Path("Image.lean").write_text("".join(
        f"def {key} : List Nat := {list(value)}\n" for key, value in symbols.items()))
    for file in ("Source", "Parsed", "Image", "Machine", "Stream", "Window", "Predicates"):
        require(digest(Path(file + ".lean")) == digest(run / (file + ".lean")),
                "source mismatch for " + file)


def replay(run, inspect_build=None):
    original = Path.cwd()
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        try:
            stage(run, root)
            audits = json.loads(Path("report.json").read_text())["audits"]
            for name, prefix in [("Source", "Antt."), ("Image", ""), ("Parsed", ""),
                                 ("Machine", "Weighted."), ("Stream", "Weighted."),
                                 ("Window", "Weighted.Window.")]:
                if name == "Machine":
                    targets = {"Weighted." + n for n in ("decoded", "execute", "lost_channel")}
                else:
                    targets = {k for k in audits if prefix and k.startswith(prefix)
                               and k.count(".") == prefix.count(".")}
                result = compile_lean(name, targets)
                for k, v in result.items():
                    require(audits.pop(k) == v, "different axiom audit " + k)
            require(not audits, "unused audits")
            checked = verify(root)
            require(checked == json.loads((run / "loop.json").read_bytes()), "different loop audit")
            failure = detached(root)
            require(failure == json.loads((run / "receipt.json").read_bytes())["detachment_rejected"],
                    "different detachment verdict")
            if inspect_build is not None:
                inspect_build(root)
        finally:
            os.chdir(original)
    print("Replayed both linked machine proofs offline. Original producer and hardware are separate.")
    return failure


if __name__ == "__main__":
    replay(Path(sys.argv[1]).resolve())
