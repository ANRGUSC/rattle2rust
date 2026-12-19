"""Bind a portable formula to typed logical variables in Lean."""

from pathlib import Path
from contracts.core import N, B

LANGUAGE = Path(__file__).with_name("Language.lean")


def env(slots, sort):
    rest = "0" if sort == N else "false"
    for i, (name, t) in reversed(list(enumerate(slots))):
        if t == sort:
            rest = f"cond (index == {i}) ({name}) ({rest})"
    return "(fun index => " + rest + ")"


def declarations(name, c):
    items = []
    for side, term in [("domain", c.pre), ("relation", c.post)]:
        slots = [("result", c.result if side == "relation" else None)]
        slots.extend(("arg" + str(i), t) for i, t in enumerate(c.inputs))
        params = " ".join(f"({x} : {'Nat' if t==N else 'Bool'})" for x, t in slots if t)
        ns, bs = env(slots, N), env(slots, B)
        key = name + "_" + side
        items.append(f"""def {key}_tree : Formula := {term.text()}
def {key} {params} : Prop := accept {ns} {bs} {key}_tree = true
theorem {key}_reflects {params} :
    {key} {' '.join(x for x,t in slots if t)} ↔ holds {ns} {bs} {key}_tree :=
  reflects _ _ _
def {key}_model (m : ScalarModel) {params} : Prop :=
  m.run {ns} {bs} {key}_tree = m.bit true
theorem {key}_transport (m : ScalarModel) {params} :
    {key}_model m {' '.join(x for x,t in slots if t)} ↔ {key} {' '.join(x for x,t in slots if t)} :=
  m.transport _ _ _
#print axioms {key}_transport
#print axioms {key}_reflects
""")
    return "\n".join(items)
