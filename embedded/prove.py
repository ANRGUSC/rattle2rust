from fields import OUT, HERE, items
from contracts.lean import LANGUAGE, declarations
from r2r.proof import expr, clause
from r2r.contract_study import run_lean
import sys


def block(f, b, lo, size, arch):
    name = f.name
    tag = "Cert_" + name + "_" + arch
    machine = (
        (OUT / (name + "_" + arch + ".lean"))
        .read_text()
        .replace("import RV2Lean.Rules", "")
    )
    import re

    pair = re.search(
        r"\* 2\^(\d+)\).*?a0 / 2\^(\d+)", machine.split("def scalar")[1], re.S
    )
    if pair:
        ns = "Shiftc" if arch.endswith("c") else "Shift"
        machine = (
            machine[: machine.index("  have expansion")]
            + f"  exact {ns}.verified (2^{pair[1]}) (2^{pair[2]}) image rfl rfl checked x y z s\n\n"
            + machine[machine.index("end Cert_") :]
        )
    spec = clause(f.clauses[0][2], dict(word="x.val", result="v"))
    source = expr(f.body, dict(word="x.val"))
    correct = "C.Correct" if arch.endswith("c") else "Correct"
    w = size.bit_length() - 1
    if size == 2**32:
        proof = "rw [show scalar x.val y.val z.val = mask x.val by rfl, unmask, Nat.div_one, Nat.mod_eq_of_lt x.isLt]"
    elif "&&& unsigned" in machine.split("def scalar")[1].split("/--")[0]:
        proof = f"exact lowBits x {w}"
    elif " * 2^" in machine.split("def scalar")[1].split("/--")[0]:
        proof = (
            f"exact pairShift x {2**(32-w-lo)} {2**lo} {size} (by decide) (by decide)"
        )
    else:
        proof = f"exact highBits x {2**lo} {size} (by decide)"
    body = f"""
namespace {tag}
{declarations(name,b.contract)}
def source (x : W) : Nat := {source}
theorem relation (x : W) (v : Nat) :
    {name}_relation v x.val ↔ {spec} := by
  rw [{name}_relation_reflects]
  rfl
theorem math (x : W) : source x = (x.val / {2**lo}) % {size} := by
  exact fieldMath x {2**lo} {w}
theorem agreement (x y z : W) : scalar x.val y.val z.val = source x := by
  rw [math]
  {proof}
theorem application (x y z : W) (s : State) :
    {correct} image (enter image.entry x.val y.val z.val s) (source x) := by
  rw [← agreement x y z]
  exact scalar_correct _ _ _ _
theorem satisfies (r : Recurrences) (x y z : W) (s : State) :
    ∃ v, {correct} image (enter image.entry x.val y.val z.val s) v ∧
      v < {size} ∧ ({spec}) ∧ {name}_relation_model r.scalar v x.val := by
  refine ⟨source x, application x y z s, ?_, math x, ?_⟩
  · rw [math]; exact Nat.mod_lt _ (by decide)
  · rw [{name}_relation_transport, relation]; exact math x
#print axioms relation
#print axioms math
#print axioms agreement
#print axioms application
#print axioms satisfies
end {tag}
"""
    return machine + body, [
        tag + "." + g
        for g in "correspondence scalar_correct relation math agreement application satisfies".split()
    ]


def batch(arch, i, n):
    chunks = [
        "import RV2Lean.Rules",
        LANGUAGE.read_text(),
        LANGUAGE.with_name("Primitives.lean").read_text(),
        (HERE / "Field.lean").read_text(),
    ]
    goals = []
    for row in list(items())[i : i + n]:
        fragment, names = block(*row, arch)
        chunks.append(fragment)
        goals.extend(names)
    path = OUT / f"Fields_{arch}_{i}.lean"
    path.write_text("\n".join(chunks))
    print(path.name, run_lean(path, goals), flush=True)


if __name__ == "__main__":
    batch(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
