"""Replay the machine theorem offline in a fresh directory, ignoring shipped oleans."""
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

from receipt import EXAMPLE, digest, reconstruct, require
from check import compile_lean
from check_loop import verify
from firmware import translate, window


def stage(run, root):
    # Never execute a Lean file supplied by a run except the pinned translation.
    # Generate every other module from current sources and extracted image bytes.
    reconstruct(run)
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


def replay(run):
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
        finally:
            os.chdir(original)
    print("Replayed both linked machine proofs offline. Original producer and hardware are separate.")


if __name__ == "__main__":
    replay(Path(sys.argv[1]).resolve())
