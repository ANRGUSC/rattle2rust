"""Independently extract the actual reader expressions from the pinned Rust crate."""

import re, sys, tarfile
import z3 as z
from fields import HERE, items
from select_fields import manifest
from r2r.front import demand
from r2r.semantics import symbolic


def reader(expression, x):
    # Recognize only the PAC's scalar reader constructors. Evaluate narrowing
    # and Boolean comparison explicitly so a too-small return type cannot pass.
    body = re.fullmatch(r"\w+_R::new\((.+)\)", expression)
    demand(body, "unsupported constructor " + expression)
    term = body[1]
    cast = re.fullmatch(r"\((.*)\) (as u(?:8|16|32)|!= 0)", term)
    if cast:
        term = cast[1]
    if term == "self.bits":
        y = x
    else:
        m = re.fullmatch(
            r"(?:self.bits|\(self.bits >> (\d+)\)) & (0x[0-9a-f_]+|\d+)", term
        )
        demand(m, "unsupported expression " + term)
        shift = int(m[1] or 0)
        mask = int(m[2], 0)
        demand(shift < 32 and mask < 2**32, "invalid bit range")
        y = z.LShR(x, shift) & mask
    if not cast:
        return y
    if cast[2] == "!= 0":
        return z.If(y != 0, z.BitVecVal(1, 32), z.BitVecVal(0, 32))
    n = int(cast[2][4:])
    return z.ZeroExt(32 - n, z.Extract(n - 1, 0, y))


def verify(archive):
    frozen = manifest(archive)
    demand(frozen == (HERE / "fields.tsv").read_text(), "independent selection changed")
    x = z.BitVec("snapshot", 32)
    with tarfile.open(archive) as tar:
        for row, (fn, _, lo, size) in zip(
            frozen.splitlines()[1:], items(), strict=True
        ):
            module, name, *_ = row.split("\t")
            raw = tar.extractfile("esp32c3-0.28.0/src/" + module).read().decode()
            (body,) = re.findall(
                r"pub fn " + name + r"\(&self\) -> \w+_R \{\s*([^{}]+?)\s*\}", raw
            )
            original = reader(body, x)
            checks = []
            port = symbolic(fn.body, {"word": x}, checks)
            expected = z.LShR(x, lo) & (size - 1)
            solver = z.SolverFor("QF_BV")
            solver.add(z.Not(z.And(*checks, original == port, original == expected)))
            demand(solver.check() == z.unsat, fn.name)
    print("All 100 Rust reader expressions agree with ports and documented layouts")


if __name__ == "__main__":
    verify(sys.argv[1])
