"""Export a z3 contract from diverse/specifications.py as a Lean BitVec term.

The translation is operator by operator and is *trusted*: Lean proves the ELF
equal to the exported term, not to the Python text. `check_vectors` compares
the term, evaluated by Lean, with z3 on fixed inputs to catch export slips.
"""
from pathlib import Path
import random
import sys

import z3 as z

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "diverse")]

WORD = {z.Z3_OP_BADD: "+", z.Z3_OP_BMUL: "*", z.Z3_OP_BAND: "&&&", z.Z3_OP_BOR: "|||",
        z.Z3_OP_BXOR: "^^^", z.Z3_OP_BSUB: "-"}
CALL = {  # SMT-LIB division, including division by zero
    z.Z3_OP_BUDIV: "BitVec.smtUDiv", z.Z3_OP_BUDIV_I: "BitVec.smtUDiv",
    z.Z3_OP_BSDIV: "BitVec.smtSDiv", z.Z3_OP_BSDIV_I: "BitVec.smtSDiv"}
SHIFT = {z.Z3_OP_BSHL: "({} <<< {})", z.Z3_OP_BLSHR: "({} >>> {})",
         z.Z3_OP_BASHR: "(BitVec.sshiftRight' {} {})"}
ORDER = {z.Z3_OP_ULT: ("ult", 0, 0), z.Z3_OP_ULEQ: ("ult", 1, 1), z.Z3_OP_UGT: ("ult", 1, 0),
         z.Z3_OP_UGEQ: ("ult", 0, 1), z.Z3_OP_SLT: ("slt", 0, 0), z.Z3_OP_SLEQ: ("slt", 1, 1),
         z.Z3_OP_SGT: ("slt", 1, 0), z.Z3_OP_SGEQ: ("slt", 0, 1)}


def lean_term(expr, names):
    """Lean text with one `let` per shared operator node."""
    lines, done = [], {}

    def go(e):
        key = e.get_id()
        if key in done:
            return done[key]
        if z.is_bv_value(e):
            out = f"{e.as_long()}#{e.size()}"
        elif z.is_const(e) and e.decl().kind() == z.Z3_OP_UNINTERPRETED:
            out = names[e.decl().name()]
        else:
            k, a = e.decl().kind(), [go(c) for c in e.children()]
            if k in WORD:
                out = "(" + f" {WORD[k]} ".join(a) + ")"
            elif k in CALL:
                out = f"({CALL[k]} {a[0]} {a[1]})"
            elif k in (z.Z3_OP_BUREM, z.Z3_OP_BUREM_I):
                out = f"({a[0]} % {a[1]})"
            elif k in SHIFT:
                out = SHIFT[k].format(*a)
            elif k == z.Z3_OP_BNEG:
                out = f"(-{a[0]})"
            elif k == z.Z3_OP_BNOT:
                out = f"(~~~{a[0]})"
            elif k == z.Z3_OP_CONCAT:
                out = "(" + " ++ ".join(a) + ")"
            elif k == z.Z3_OP_EXTRACT:
                hi, lo = e.params()
                out = f"(BitVec.extractLsb' {lo} {hi - lo + 1} {a[0]})"
            elif k == z.Z3_OP_ZERO_EXT:
                out = f"(BitVec.zeroExtend {e.size()} {a[0]})"
            elif k == z.Z3_OP_SIGN_EXT:
                out = f"(BitVec.signExtend {e.size()} {a[0]})"
            elif k == z.Z3_OP_ITE:
                out = f"(bif {a[0]} then {a[1]} else {a[2]})"
            elif k == z.Z3_OP_EQ:
                out = f"({a[0]} == {a[1]})"
            elif k == z.Z3_OP_DISTINCT and len(a) == 2:
                out = f"(!({a[0]} == {a[1]}))"
            elif k in ORDER:
                op, swap, negate = ORDER[k]
                x, y = reversed(a) if swap else a
                out = f"(BitVec.{op} {x} {y})"
                if negate:
                    out = f"(!{out})"
            elif k == z.Z3_OP_AND:
                out = "(" + " && ".join(a) + ")"
            elif k == z.Z3_OP_OR:
                out = "(" + " || ".join(a) + ")"
            elif k == z.Z3_OP_NOT:
                out = f"(!{a[0]})"
            elif k == z.Z3_OP_TRUE:
                out = "true"
            elif k == z.Z3_OP_FALSE:
                out = "false"
            else:
                raise ValueError("unsupported contract operator " + str(e.decl()))
            ty = "Bool" if z.is_bool(e) else f"BitVec {e.size()}"
            name = f"t{len(lines)}"
            lines.append(f"  let {name} : {ty} := {out}\n")
            out = name
        done[key] = out
        return out

    result = go(expr)
    return "".join(lines) + "  " + result + "\n"


def contract(category, key):
    import specifications
    xyz = z.BitVecs("x y z", 32)
    expr = getattr(specifications, category)(key, *xyz)
    return (z.BitVecVal(expr, 32) if type(expr) is int else expr), xyz


def vectors(count=24):
    rng = random.Random("campaign8 contract export")
    edge = [0, 1, 7, 31, 32, 127, 128, 255, 544, 65535, 0x7fffffff, 0x80000000, 0xffffffff]
    pick = lambda: rng.choice([rng.choice(edge), rng.getrandbits(32), rng.getrandbits(8), rng.getrandbits(16)])
    return [(0, 0, 0), (0xffffffff,) * 3] + [(pick(), pick(), pick()) for _ in range(count - 2)]


def module(category, key):
    """Lean module text and the values z3 expects from its `#eval`."""
    expr, xyz = contract(category, key)
    body = lean_term(expr, {"x": "x", "y": "y", "z": "z"})
    cases = vectors()
    expected = [z.simplify(z.substitute(expr, *((v, z.BitVecVal(n, 32)) for v, n in zip(xyz, c)))).as_long()
                for c in cases]
    calls = ", ".join(f"spec {a} {b} {c}" for a, b, c in cases)
    text = (f"def spec (x y z : BitVec 32) : BitVec 32 :=\n{body}"
            f"#eval ([{calls}] : List (BitVec 32)).map BitVec.toNat\n")
    return text, expected
