from fields import OUT, items
from r2r.build import emulate, qemu, code
from r2r.semantics import run
import random, hashlib, json


def execute():
    rows = []
    for f, b, lo, size in items():
        rng = random.Random(f.name)
        mask = (size - 1) << lo
        edges = [0, 2**32 - 1, mask, mask ^ (2**32 - 1)] + [1 << i for i in range(32)]
        xs = edges + [rng.getrandbits(32) for _ in range(128 - len(edges))]
        cases = [((x,), x // (1 << lo) % size) for x in xs]
        if any(run(f.body, {"word": x}) != want for (x,), want in cases):
            raise ValueError(f.name)
        for arch in ("rv32im", "rv32imc"):
            elf = OUT / (f.name + "_" + arch + ".elf")
            rows.append(
                dict(
                    name=f.name,
                    arch=arch,
                    elf=hashlib.sha256(elf.read_bytes()).hexdigest(),
                    text=code(elf)[1].hex(),
                    unicorn=emulate(elf, cases),
                    qemu=qemu(elf, cases, arch),
                )
            )
    (OUT / "runs.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(len(rows), "images tested")


if __name__ == "__main__":
    execute()
