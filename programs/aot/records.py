"""Compare the rebuilt evidence, separating object metadata from executable bytes."""

from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1] / "build/aot"


def read(d, name):
    return json.loads((d / (name + ".json")).read_bytes())


def compare():
    if read(HERE, "encodings") != read(OUT, "encodings"):
        raise ValueError("encoding audit")
    for group in ("dev", "held"):
        # Rust can include build paths in its ELF metadata. Each run checks its
        # own full ELF digests. Compare the executable sections across checkouts.
        original = read(HERE, group)
        current = read(OUT, group)
        for r in original + current:
            for target in ("rv32im", "rv32imc"):
                del r[target + "_sha256"]
        if original != current:
            raise ValueError((group, "trace or Rattle source drift"))
        for suffix in ("-machine", "-compressed", "-c3"):
            if read(HERE, group + suffix) != read(OUT, group + suffix):
                raise ValueError((group, suffix))
    print("all per-image checks agree")


if __name__ == "__main__":
    compare()
