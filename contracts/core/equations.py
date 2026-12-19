"""Compare the executable fragments, ignoring only binder and equation syntax."""

import re
from . import OPS, N, B, P


def common_equations(antt, lean):
    equations = []
    for fun, sort in [("number", N), ("flagValue", B), ("accept", P)]:
        rows = re.findall(r"^" + fun + r" ns bs (.+?) = (.+)$", antt, re.M)
        left = [(pat.strip("()"), rhs) for pat, rhs in rows]
        block = lean.split("def " + fun + " ", 1)[1].split("\n\n", 1)[0]
        right = re.findall(r"^  \| (.+?) => (.+)$", block, re.M)
        constructors = [pat.split()[0] for pat, rhs in left]
        if left != right or sorted(constructors) != sorted(
            k for k, v in OPS.items() if v[0] == sort
        ):
            raise ValueError("interpreter mismatch in " + fun)
        equations += [f"{fun} ns bs ({pat}) = {rhs}" for pat, rhs in left]
    return equations
