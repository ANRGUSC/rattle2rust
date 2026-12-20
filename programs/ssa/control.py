"""Build concrete Lean propositions from the hash-checked edge lists."""

import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1] / "build" / "ssa"


def nat(n):
    if type(n) is not int or not 0 <= n < 2**64:
        raise ValueError("bad operand")
    return str(n)


def moves(xs):
    return "[" + ",".join(f"({nat(d)},{nat(a)},{nat(b)})" for d, (a, b) in xs) + "]"


def edge(e, n):
    x, y = e["source"], e["target"]
    if not (x < n and y < n):
        raise ValueError("edge leaves function")
    ws = "[" + ",".join(f"({nat(d)},{nat(t)})" for d, t in e["writes"]) + "]"
    return f'⟨{nat(x)},{nat(y)},{moves(e["phi"])},{moves(e["reads"])},{ws}⟩'


def read(tag):
    return json.loads((HERE / (tag + ".json")).read_bytes())


def campaign():
    yield "import Control\nopen SSA\nnamespace Frozen"
    yield "set_option maxRecDepth 12000\nset_option maxHeartbeats 4000000"
    names = []
    counts = []
    programs = read("dev-results") + read("held-results")
    checks = read("dev-static") + read("held-static")
    for i, (p, c) in enumerate(zip(programs, checks, strict=True), 1):
        raw = (OUT / f"{i:03}/graph.json").read_bytes()
        if (
            p["index"],
            c["index"],
            p["source"],
            p["ir"],
            hashlib.sha256(raw).hexdigest(),
        ) != (i, i, c["source"], c["ir"], c["graph"]):
            raise ValueError(("input changed", i))
        graph = json.loads(raw)
        cases = [edge(e, len(f)) for f in graph for block in f for e in block]
        moves = sum(len(e["phi"]) for f in graph for block in f for e in block)
        if (len(graph), sum(map(len, graph)), len(cases), moves) != (
            p["functions"],
            c["terms"],
            c["edges"],
            c["phi_writes"],
        ):
            raise ValueError(("incomplete graph", i))
        counts.append((len(cases), moves))
        name = f"app{i:03}"
        names.append(name)
        yield f"def {name} : List Edge := [\n  " + ",\n  ".join(cases) + "]"
        yield f"theorem {name}_ok : {name}.all valid = true := by decide +kernel"
    if (len(names), *map(sum, zip(*counts))) != (100, 3781, 728):
        raise ValueError("wrong campaign")
    yield "def book := [" + ",".join(names) + "].flatten"
    yield "theorem checked : book.all valid = true := by"
    yield "  simp only [book,List.all_flatten,List.all_cons,List.all_nil,Bool.and_self," + ",".join(
        n + "_ok" for n in names
    ) + "]"
    yield """
theorem campaign {State : Type} (body : State → Option (Step State)) (n : Nat) (s : State) :
    run book body lowered n s = run book body parallel n s :=
  schedules book checked body n s

#print axioms checked
#print axioms campaign
end Frozen
"""


if __name__ == "__main__":
    (OUT / "Campaign.lean").write_text("\n".join(campaign()))
