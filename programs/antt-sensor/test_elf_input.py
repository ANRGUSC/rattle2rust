"""Check negative controls against a locally built layout with Sensor.olean."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from elf_input import render


def check(layout: Path) -> None:
    layout = layout.resolve()
    original = (layout / "firmware.elf").read_bytes()
    bad_load = "ELF load does not match the certified entry and segment"

    def altered(offset: int) -> bytes:
        changed = bytearray(original)
        changed[offset] ^= 4
        return bytes(changed)

    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        elf = folder / "firmware.elf"
        shutil.copyfile(Path(__file__).with_name("ElfImage.lean"), folder / "ElfImage.lean")
        env = {**os.environ, "LEAN_PATH": os.pathsep.join((tmp, str(layout)))}
        lean = [os.environ.get("LEAN", "lean"), "-j1", "-s", "65536"]

        def reject(label: str, disk: bytes, generated: bytes, reason: str) -> None:
            elf.write_bytes(generated)
            (folder / "ElfBytes.lean").write_text(render(elf), encoding="utf8")
            subprocess.run([*lean, "-o", "ElfBytes.olean", "ElfBytes.lean"],
                           cwd=folder, env=env, check=True, timeout=120)
            elf.write_bytes(disk)
            proc = subprocess.run([*lean, "ElfImage.lean"], cwd=folder, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
            if proc.returncode != 1 or reason not in proc.stdout:
                raise ValueError(f"missing rejection for {label}\n{proc.stdout}")
            print(f"Rejected {label}")

        # Padding is outside PT_LOAD. Only a whole-file comparison detects it.
        reject("stale serialized bytes", altered(116), original, "ElfBytes does not match firmware.elf")
        # Now regenerate honestly from each altered input. The theorem must fail.
        for label, image in [("changed ELF entry", altered(24)),
                             ("changed physical address", altered(52 + 12)),
                             ("changed instruction", (layout / "lost-left.elf").read_bytes())]:
            reject(label, image, image, bad_load)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layout", type=Path)
    check(parser.parse_args().layout)
