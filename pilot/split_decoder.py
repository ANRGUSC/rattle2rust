"""Replace only the decoder proof with separate Lean packet lemmas."""

from pathlib import Path
import re
import sys

PLAIN = """
theorem finishDecode :
    ([] : List Cell).map (fun c => decode (word c)) = ([] : List Instr).map some := rfl

theorem prependDecode {c : Cell} {i : Instr} {cs : List Cell} {ops : List Instr}
    (head : decode (word c) = some i)
    (tail : cs.map (fun b => decode (word b)) = ops.map some) :
    (c :: cs).map (fun b => decode (word b)) = (i :: ops).map some := by
  rw [List.map_cons, List.map_cons, head, tail]
"""

COMPRESSED = """
theorem finishDecode :
    ([] : List C.Packet).mapM C.unpack = some [] := rfl

theorem prependDecode {c : C.Packet} {i : Nat × Instr}
    {cs : List C.Packet} {ops : List (Nat × Instr)}
    (head : C.unpack c = some i) (tail : cs.mapM C.unpack = some ops) :
    (c :: cs).mapM C.unpack = some (i :: ops) := by
  rw [List.mapM_cons, head, tail]
  rfl
"""


def split(source, name):
    opening = f"namespace {name}\n"
    closing = f"end {name}\n"
    if source.count(opening) != 1 or source.count(closing) != 1:
        raise ValueError(f"Missing unique archived namespace {name}")
    block = source.split(opening)[1].split(closing)[0]
    compressed = name.endswith("rv32imc")
    packets = block.split("text := [")[1].split("]")[0].strip().split(",\n")
    ops = re.search(r"^  apply (?:C\.)?validate \[(.*)\]$", block, re.M)[1]
    ops = re.split(r", (?=\([24], )", ops) if compressed else ops.split(", ")
    steps = [COMPRESSED if compressed else PLAIN]
    for index, (packet, op) in enumerate(zip(packets, ops, strict=True)):
        packet = packet.strip()
        left = f"C.unpack ({packet})" if compressed else f"decode (word {packet})"
        proof = "rfl" if ".lui" in op else "decide +kernel"
        steps.append(f"theorem packet{index} : {left} = some ({op}) := by {proof}\n")
    chain = "finishDecode"
    for i in reversed(range(len(ops))):
        chain = f"(prependDecode packet{i} {chain})"
    before, after = block.split("theorem checked :")
    body, theorem = after.split("  · decide +kernel\n")
    return (
        opening
        + before
        + "\n".join(steps)
        + "\ntheorem checked :"
        + body
        + "  · exact "
        + chain
        + "\n"
        + theorem
        + closing
        + f"#print axioms {name}.correspondence\n"
    )


if __name__ == "__main__":
    text = Path(sys.argv[1]).read_text()
    targets = Path("names").read_text().splitlines()
    code = "import RV2Lean.Rules\nopen Machine.RiscV RV2Lean\n"
    code += "\n".join(split(text, t.removesuffix(".correspondence")) for t in targets)
    Path("App.lean").write_text(code)
