import csv
from pathlib import Path
from r2r.front import parse
from r2r.build import build
from r2r.proof import ROOT, prepare, produce
from frontends.rattle.contracts import elaborate

HERE = Path(__file__).parent
OUT = ROOT / "build/embedded"
OUT.mkdir(exist_ok=True, parents=True)


def fields():
    with (HERE / "fields.tsv").open() as f:
        for i, r in enumerate(csv.DictReader(f, delimiter="\t")):
            lo, hi = int(r["lo"]), int(r["hi"])
            size = 2 ** (hi - lo + 1)
            name = (
                "read_" + r["module"].split("/")[0] + "_" + r["reader"] + "_" + str(i)
            )
            yield name, lo, size


def source(name, lo, size):
    return f"""pub fn {name}(word: u32) -> u32
    ensures {{ result ≡ (word / {2**lo}) % {size} }}
{{
    (word >> {lo}) & {size-1}
}}
"""


def items():
    for name, lo, size in fields():
        text = source(name, lo, size)
        (f,) = parse(text)
        yield f, elaborate(f, text, "partial"), lo, size


if __name__ == "__main__":
    import sys

    if "emit" in sys.argv:
        (HERE / "fields.rt").write_text("\n".join(source(*row) for row in fields()))
    else:
        if (HERE / "fields.rt").read_text() != "\n".join(
            source(*row) for row in fields()
        ):
            raise ValueError("source differs from frozen layouts")
        lift = prepare()
        fs = [f for f, *_ in items()]
        for arch in ["rv32im", "rv32imc"]:
            for f, elf in build(fs, OUT, arch).items():
                s, g = produce(lift, None, elf, "Cert_" + f + "_" + arch)
                elf.with_suffix(".lean").write_text(s)
            print(arch, flush=True)
