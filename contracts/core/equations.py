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


def unary_equations(antt, lean):
    """Check the two recursors after spelling out the carrier identification.

    ns already contains decoded arguments in AnTT. A literal decodes directly
    and the Boolean carrier is unchanged. Only the listed patterns may differ.
    """
    equations = []
    symbols = {
        **{
            "U.◌" + op + "◌": "m." + name
            for op, name in zip("+-*/%", ("plus", "minus", "times", "divide", "rem"))
        },
        "cond": "m.chooseN",
        "uNeg": "m.neg",
        "uEq": "m.eq",
        "uPick": "m.chooseB",
        "uSame": "m.same",
        "uLt": "m.lt",
        "uLe": "m.le",
        "uBoth": "m.both",
    }
    names = [("uNumber", "num", N), ("uFlag", "flag", B), ("uAccept", "run", P)]
    for fun, target, sort in names:
        left = []
        for pat, rhs in re.findall(r"^" + fun + r" ns bs (.+?) = (.+)$", antt, re.M):
            for src, dst, _ in names:
                rhs = rhs.replace(
                    src + " ns bs ",
                    (dst if src == fun else "m." + dst + " ns bs") + " ",
                )
            op, space, rest = rhs.partition(" ")
            rhs = symbols.get(op, op) + space + rest
            rhs = rhs.replace("(bs i)", "(m.bit (bs i))")
            rhs = {
                "to_ℕ k": "m.nat k",
                "ns i": "m.nat (ns i)",
                "bs i": "m.bit (bs i)",
                "true": "m.bit true",
                "false": "m.bit false",
            }.get(rhs, rhs)
            left.append((pat.strip("()"), rhs))
        block = lean.split("def " + target + " ", 1)[1].split("\n\n", 1)[0]
        right = re.findall(r"^  \| (.+?) => (.+)$", block, re.M)
        if left != right or sorted(p.split()[0] for p, _ in left) != sorted(
            k for k, v in OPS.items() if v[0] == sort
        ):
            raise ValueError("unary interpreter mismatch in " + fun)
        equations += [f"{target} ({pat}) = {rhs}" for pat, rhs in left]
    return equations


def recurrence_laws(antt, lean):
    """Compare the six proved AnTT propositions with Lean's input fields.

    This is a spelling check for a fixed first-order fragment. Keep all
    operands, quantifiers and grouping visible, including the division guard.
    """
    names = (
        "addition",
        "subtraction",
        "multiplication",
        "zero_divisor",
        "euclidean",
        "comparisons",
    )
    fields = lean.split("structure Recurrences where\n", 1)[1].split("\n\n", 1)[0]
    rows = dict(re.findall(r"^  (\w+) : (∀ .+)$", fields, re.M))
    if set(rows) != set(names):
        raise ValueError("unexpected recurrence fields")
    result = {}
    for name in names:
        statement = antt.split("pub " + name + " : ", 1)[1].split("\n" + name + " ", 1)[
            0
        ]
        bind, body = " ".join(statement.split()).split(" → ", 1)
        args = {"(x : U.ℕ)": "x", "(x y : U.ℕ)": "x y"}[bind]
        for op, target in zip("+-*/%", ("add", "sub", "mul", "quot", "rem")):
            body = body.replace("U.◌" + op + "◌", target)
        body = body.replace("U.zero", "0").replace("≡", "=")
        body = body.replace("U.suc y", "y+1")
        body = re.sub(
            r"U\.(suc|pred) (\(\w+ x y\))",
            lambda m: m[2] + "." + ("succ" if m[1] == "suc" else "pred"),
            body,
        )
        body = body.replace("U.◌<◌ 0 y → ", "0 < y → ")
        body = body.replace("U.◌<◌ (rem x y) y", "(rem x y < y)")
        for op, symbol in (("Eq", "="), ("Le", "≤"), ("Lt", "<")):
            body = body.replace(f"So (u{op} x y)", op.lower() + " x y = true")
            body = body.replace(f"U.◌{symbol}◌ x y", f"x {symbol} y")
            body = body.replace(f"↔ (x {symbol} y)", f"↔ x {symbol} y")
        # Remove only the extra grouping of the two product factors.
        if name != "comparisons":
            body = re.sub(r"(^|→ )\((.+)\) × \((.+)\)$", r"\1\2 ∧ \3", body)
        result[name] = "∀ " + args + ", " + body.replace(" × ", " ∧ ")
        if rows[name] != result[name]:
            raise ValueError("recurrence mismatch in " + name)
    return result
