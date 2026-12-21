"""Serialize the whole binary for Lean. ELF interpretation lives in ElfImage.lean."""

import argparse
from pathlib import Path


def render(path: Path) -> str:
    data = path.read_bytes()
    # Keep Lean's expression depth bounded even for the zero padding before .text.
    chunks = ",\n  ".join(str(list(data[i:i+64])) for i in range(0, len(data), 64))
    return ("namespace Weighted.Loop\n"
            "def firmwareBytes : List Nat := List.flatten [\n  "
            + chunks + "]\nend Weighted.Loop\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(render(args.elf), encoding="utf8")
