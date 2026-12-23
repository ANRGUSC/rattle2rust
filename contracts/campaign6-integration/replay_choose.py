"""Compile exact upstream fixture, check the actual ELF with Lean separately."""
import argparse
import hashlib
import json
from pathlib import Path
import random
import subprocess

from elftools.elf.elffile import ELFFile
from r2r.build import compile_rs, link, qemu

SOURCE_SHA = "e8f5176949e41897c019d794679c3d739b4cf80a70b74b6ffb4988d92d4e1e58"
ELF_SHA = "5536d08c2ab4302c9bfab20ed6ae156aebc4988008f723cf72391cb9b6a8bede"
DECL = "fn choose(x: u32, y: u32) -> u32 {"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def replay(source, work):
    if sha(source) != SOURCE_SHA:
        raise ValueError("wrong upstream source")
    s = source.read_text()
    if s.count(DECL) != 1 or s.count("#[total]\n") != 3:
        raise ValueError("unexpected source shape")
    # Only erase the three Rattle attributes and export the chosen function
    # under the C ABI. No changes to any function body.
    rust = "#![no_std]\n" + s.replace("#[total]\n", "").replace(
        DECL, '#[no_mangle]\npub extern "C" ' + DECL)
    src, obj, elf = (work / name for name in ("source.rs", "choose.o", "choose.elf"))
    src.write_text(rust)
    compile_rs(src, obj, "rv32im")
    link(obj, elf, "choose", "rv32im")
    rng = random.Random(881)
    rows = [(0, 0), (0, 1), (1, 0), (2**32-1, 0), (0, 2**32-1)]
    rows += [(rng.randrange(2**32), rng.randrange(2**32)) for _ in range(64)]
    count = qemu(elf, [(row, row[0]^row[1] if row[0] < row[1] else row[1])
                       for row in rows], "rv32im")
    if count != len(rows):
        raise ValueError("incomplete QEMU evidence")
    # Keep the ELF valid, but change exactly one XOR to OR. The linked proof
    # must reject the unchanged certificate expression on these bytes.
    with elf.open("rb") as f:
        text = ELFFile(f).get_section_by_name(".text")
        offset, code = text["sh_offset"], text.data()
    xors = [i for i in range(0, len(code), 4)
            if (int.from_bytes(code[i:i+4], "little") & 0x707f) == 0x4033]
    if len(xors) != 1:
        raise ValueError("expected exactly one XOR mutation target")
    pos = offset + xors[0]
    mutant = bytearray(elf.read_bytes())
    original = int.from_bytes(mutant[pos:pos+4], "little")
    mutant[pos:pos+4] = ((original & ~0x7000) | 0x6000).to_bytes(4, "little")
    negative = work / "mutant" / "choose.elf"
    negative.parent.mkdir()
    negative.write_bytes(mutant)
    result = {"mutant_sha256": sha(negative), "source_sha256": sha(source), "rust_sha256": sha(src),
              "elf_sha256": sha(elf), "matches_local_reference_elf": sha(elf) == ELF_SHA,
              "rustc": subprocess.check_output(["rustc", "--version"], text=True).strip(),
              "qemu_cases": count,
              "proof_scope": "see LinkedChoose.lean; exact fresh ELF bytes checked there"}
    (work / "linked-choose.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("work", type=Path)
    args = p.parse_args()
    replay(args.source.resolve(), args.work.resolve())
