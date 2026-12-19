"""Instantiate the interpreter and prove source-clause equivalences by conversion."""

from pathlib import Path
from contracts.core import N

PRIMITIVES = Path(__file__).with_name("Primitives.antt")
LANGUAGE = Path(__file__).with_name("Language.antt")


def environment(variables, sort):
    default = "0" if sort == N else "false"
    for i, (x, t) in reversed(list(enumerate(variables))):
        if t == sort:
            default = f"cond (eqb index {i}) {x} ({default})"
    return "(λ index. " + default + ")"


def theorems(binding, contract=None):
    """Raw clause text is deliberately *not* pretty-printed through the term parser."""
    c = contract or binding.contract
    b = binding
    params = list(zip(b.args, c.inputs))
    out = []
    for kind, side, tree in [
        ("requires", "domain", c.pre),
        ("ensures", "relation", c.post),
    ]:
        variables = [("result", c.result if side == "relation" else None), *params]
        ns = environment(variables, N)
        from contracts.core import B

        bs = environment(variables, B)
        quantifiers = " ".join(
            "(" + x + " : " + ("ℕ" if t == N else "Bool") + ")"
            for x, t in variables
            if t
        )
        if quantifiers:
            quantifiers += " → "
        binders = " ".join(x for x, t in variables if t)
        raw = " × ".join("(" + t + ")" for t in b.raw(kind)) or "(zero ≡ zero)"
        name = b.name + "_" + side
        out.append(f"""abbrev pub {name}_tree : Formula
{name}_tree = {tree.text()}

pub {name} : {quantifiers}{raw} ↔ So (accept {ns} {bs} {name}_tree)
{name} {binders} =
  ((reflects {ns} {bs} {name}_tree).1, (reflects {ns} {bs} {name}_tree).0)

pub {name}_unary : {quantifiers}{raw} ↔ So (uAccept (decodeEnv {ns}) {bs} {name}_tree)
{name}_unary {binders} =
  let h = {name} {binders} in
  let e = native_complete {ns} {bs} {name}_tree in
  (λ p. sym e ∙ h.0 p, λ q. h.1 (e ∙ q))
""")
    return "\n".join(out)


def render(bindings):
    uses, body = PRIMITIVES.read_text().split("\n\n", 1)
    return (
        uses
        + "\n"
        + LANGUAGE.read_text()
        + "\n"
        + body
        + "\n"
        + "\n".join(theorems(b) for b in bindings)
    )
