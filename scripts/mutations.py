"""Check three independent rejection paths, keeping negative proofs out of the artifact."""

from r2r.model import candidate
from r2r.proof import *
from r2r.build import build, emulate, vectors
from r2r.semantics import validate
import json


def rejected(fn):
    try:
        fn()
    except ValueError as ex:
        return str(ex)
    raise AssertionError("mutation passed")


def main():
    out = Path("build/negative")
    out.mkdir(exist_ok=True, parents=True)
    records = []
    lift = prepare()
    for n, bad in [
        ("max", "if a < b {a} else {b}"),
        ("mac", "x.wrapping_mul(y).wrapping_sub(bias)"),
        ("bounded", "x.wrapping_add(2)"),
    ]:
        f = parse((ROOT / f"examples/{n}.rt").read_text())[0]
        g = candidate(f, bad)
        smt = rejected(lambda: validate(f, g.body))
        # Deliberately compile the injected body without a postcondition as a negative control.
        from dataclasses import replace

        for target in ("rv32im", "rv32imc"):
            elf = build([replace(g, clauses=[])], out, target)[f.name]
            mismatch = rejected(lambda: emulate(elf, vectors(f)))
            demand("RV mismatch" in mismatch, "unexpected negative control error")
            level = verify(f, elf, lift)
            demand(level == "scalar", "expected only the machine theorem")
            records.append(
                dict(
                    case=n,
                    target=target,
                    change=bad,
                    smt=smt,
                    differential=mismatch,
                    proof=level,
                )
            )
    Path("results/mutations.json").write_text(json.dumps(records, indent=1) + "\n")


if __name__ == "__main__":
    main()
