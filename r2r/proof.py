"""Generate a source-side specification without inspecting the compiled implementation."""

import sys, re, os, hashlib, subprocess
from pathlib import Path
from .front import *
from .semantics import validate
from .build import command, code

ROOT = Path(__file__).resolve().parents[1]
RV = Path(os.getenv("RV2LEAN_DIR", ROOT.parent / "rv2lean")).resolve()


def expr(e, d):
    o = e.op
    if o == "var":
        return d[e.args[0]]
    if o == "num":
        return str(e.args[0])
    if o == "bool":
        return "True" if e.args[0] else "False"
    if o == "seq":
        return expr(e.args[-1], d)
    a, *args = [expr(x, d) for x in e.args]
    if o == "!":
        return f"(¬ {a})" if e.ty == B else f"(4294967295 - {a})"
    b = args[0]
    if o == "if":
        return f"(if {a} then {b} else {args[1]})"
    if o == "midpoint":
        return f"(({a} + {b}) / 2)"
    if o == "abs_diff":
        return f"(({a} - {b}) + ({b} - {a}))"
    if o in ["min", "max"]:
        return f"({o} {a} {b})"
    if o == "rotate_left":
        return f"(mask (({a} * 2^({b} % 32)) ||| ({a} / 2^(32 - {b} % 32))))"
    if o == "rotate_right":
        return f"(mask (({a} / 2^({b} % 32)) ||| ({a} * 2^(32 - {b} % 32))))"
    op = {
        "wrapping_add": "+",
        "wrapping_mul": "*",
        "wrapping_sub": "-",
        "wrapping_shl": "<<",
        "wrapping_shr": ">>",
        "==": "=",
        "!=": "≠",
        "&&": "∧",
        "||": "∨",
        "&": "&&&",
        "|": "|||",
        "^": "^^^",
        "<=": "≤",
        ">=": "≥",
    }.get(o, o)
    if op in ("<<", ">>"):
        b = f"(2 ^ ({b} % 32))"
        op = "*" if op == "<<" else "/"
    if op == "-" and o == "wrapping_sub":
        return f"(mask ({a} + modulus - {b}))"
    if o == "saturating_add":
        return f"(min 4294967295 ({a} + {b}))"
    if o == "saturating_sub":
        return f"({a} - {b})"
    r = f"({a} {op} {b})"
    return (
        "(mask " + r + ")"
        if o.startswith("wrapping") or o in ["&", "|", "^", "<<", ">>"]
        else r
    )


def clause(t, d, bool_result=False):
    if " × " in t:
        return (
            "("
            + " ∧ ".join(clause(a[2:-2], d, bool_result) for a in t.split(" × "))
            + ")"
        )

    def prop(n):
        if n in ("true", "false"):
            return n.title()
        if n == "result" and bool_result:
            return "(" + d[n] + " = 1)"
        return d[n]

    if m := re.fullmatch(r"(\w+) ≡ (\w+)", t):
        a, b = m.groups()
        if any(
            t0 in ("true", "false")
            or (t0 == "result" and bool_result)
            or d.get(t0, "").endswith(" = 1)")
            for t0 in (a, b)
        ):
            return f"({prop(a)} ↔ {prop(b)})"
    if m := re.fullmatch(r"result ≡ cond (\w+) (\w+) \( not (\w+) \)", t):
        a, b, c = map(prop, m.groups())
        return f"({prop('result')} ↔ (if {a} then {b} else ¬ {c}))"

    def atom(s):
        return d[s] if s in d else str(int(s))

    if m := re.fullmatch(r"\( result ≡ true \) ↔ \( (\w+) ≤ (\w+) \)", t):
        return f"(({d['result']} = 1) ↔ ({atom(m[1])} ≤ {atom(m[2])}))"
    if m := re.fullmatch(r"result ≡ eqb \( (\w+) / (\w+) % 2 \) 1", t):
        return (
            f"({d['result']} = (if {atom(m[1])} / {atom(m[2])} % 2 = 1 then 1 else 0))"
        )

    def term(s):
        if m := re.fullmatch(r"\( (\w+) / (\d+) \) % (\d+)", s):
            return f"(({atom(m[1])} / {int(m[2])}) % {int(m[3])})"
        if m := re.fullmatch(r"(\w+) - (\w+)", s):
            return f"({atom(m[1])} - {atom(m[2])})"
        if m := re.fullmatch(r"cond (\w+) (\w+) (\w+)", s):
            return f"(if {prop(m[1])} then {atom(m[2])} else {atom(m[3])})"

        if m := re.fullmatch(r"(\w+) % 65536 \* 65536 \+ (\w+) / 65536", s):
            return f"({atom(m[1])} % 65536 * 65536 + {atom(m[2])} / 65536)"
        if m := re.fullmatch(r"(\w+) \* 3 \+ 8", s):
            return f"({atom(m[1])} * 3 + 8)"
        if m := re.fullmatch(r"cond \( ltb (\w+) (\w+) \) (\w+) (\w+)", s):
            a, b, c, k = map(atom, m.groups())
            return f"(if {a} < {b} then {c} else {k})"
        if m := re.fullmatch(r"(\w+) ([+*]) (\w+)", s):
            a, op, b = m.groups()
            return f"({atom(a)} {op} {atom(b)})"
        return atom(s)

    l, op, r = re.fullmatch(r"(.+) (≡|≤|<|>|≥|≢) (.+)", t).groups()
    return f"({term(l)} {op.replace('≡','=').replace('≢','≠')} {term(r)})"


PRELUDE = """
open Machine.RiscV RV2Lean
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
abbrev WordR := Fin (2^32)
theorem fullMask (x : WordR) : mask (mask (modulus - 1) &&& x.val) = x.val := by
  change mask ((2^32 - 1) &&& x.val) = _
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  exact Nat.mod_eq_of_lt x.isLt
theorem booleanSelect (x y : WordR) (hx : x.val < 2) :
    mask (mask (modulus - x.val) &&& y.val) = (if x.val = 1 then y.val else 0) := by
  by_cases h : x.val = 1
  · rw [h, if_pos rfl]; exact fullMask y
  · rw [if_neg h, show x.val = 0 by omega]
    change mask (0 &&& y.val) = 0
    rw [Nat.zero_and]; rfl
theorem rSatSub (x : WordR) (k : Nat) (hk : k < 2^32) :
    let v := mask (addImm x.val (-(k:Int)))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - k := by
  dsimp only
  have hv : mask (addImm x.val (-(k:Int))) = if x.val < k then (2^32 + x.val - k) else x.val - k := by
    simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
    split <;> split <;> omega
  rw [hv]
  split
  · rw [if_pos (by omega : x.val < 2^32 + x.val - k)]
    change mask (0 &&& _) = _
    rw [Nat.zero_and, show x.val - k = 0 by omega]; rfl
  · rw [if_neg (by omega : ¬x.val < x.val - k)]
    exact fullMask ⟨x.val - k, by omega⟩
theorem rSatDec (x : WordR) :
    let v := mask (addImm x.val (-1))
    mask (mask (addImm (mask (if x.val < v then 1 else 0)) (-1)) &&& v) = x.val - 1 := by
  dsimp only
  by_cases h : x.val = 0
  · rw [h]; rfl
  · have hv : mask (addImm x.val (-1)) = x.val - 1 := by
      simp only [addImm, signed32, unsigned, sext, mask, modulus, Int.ofNat_eq_natCast, Int.natCast_pow]
      split <;> omega
    rw [hv, if_neg (by omega : ¬x.val < x.val - 1)]
    exact fullMask ⟨x.val - 1, by omega⟩
theorem rLow (a : Nat) : mask (mask a &&& unsigned 1) = (if a % 2 = 1 then 1 else 0) := by
  change mask (mask a &&& 1) = _
  rw [Nat.and_one_is_mod]
  unfold mask modulus
  split <;> omega
theorem rFlag (a : Nat) :
    mask (mask a &&& unsigned 1) = (if mask (mask a &&& 1) = 1 then 1 else 0) := by
  change mask (mask a &&& unsigned 1) = (if mask (mask a &&& unsigned 1) = 1 then 1 else 0)
  rw [rLow]
  split <;> rfl
theorem xor_true : mask (mask 1 ^^^ unsigned 1) = 0 := by decide +kernel
theorem xor_false : mask (mask 0 ^^^ unsigned 1) = 1 := by decide +kernel
theorem rOr (a b : Nat) : mask (mask a ||| mask b) = mask (a ||| b) := by
  unfold mask modulus
  rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod, Nat.or_mod_two_pow]
theorem swapped (x : WordR) :
    mask ((x.val * 2^16) ||| (x.val / 2^16)) = x.val % 65536 * 65536 + x.val / 65536 := by
  have hb : x.val / 2^16 < 2^16 := by omega
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  unfold mask modulus
  omega
theorem rBound (x : WordR) : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt
"""


def bridge(f, name, c):
    witness = validate(f)
    d = dict(zip(f.args, ["x.val", "y.val", "z.val"]))
    abi = []
    for n, ty in f.args.items():
        if ty == B:
            abi.append(f"({d[n]} < 2)")
            d[n] = f"({d[n]} = 1)"
    body = expr(f.body, d)
    if f.ret == B:
        body = f"(if {body} then 1 else 0)"
    req = abi + [clause(t, d) for k, _, t in f.clauses if k == "requires"]
    post = [
        clause(t, dict(d, result="v"), f.ret == B)
        for k, _, t in f.clauses
        if k == "ensures"
    ]
    hypotheses = " ".join(f"(h{i} : {h})" for i, h in enumerate(req))
    correct = "C.Correct" if c else "Correct"
    src = f"""
namespace {name}
def source (x y z : WordR) : Nat := {body}
"""
    if req:
        vals = " ".join(
            f"⟨{int(v)}, by decide⟩" for v in [*witness.values(), 0, 0, 0][:3]
        )
        src += f"""theorem inhabited : ∃ x y z : WordR, {' ∧ '.join(req)} := by
  exact ⟨{vals.replace('⟩ ⟨','⟩, ⟨')}, by decide +kernel⟩
#print axioms inhabited
"""
    src += f"""theorem application (x y z : WordR) (s : State) {hypotheses} :
    {correct} image (enter image.entry x.val y.val z.val s) (source x y z) := by
  have h : scalar x.val y.val z.val = source x y z := by
    first
      | (simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mod_mod] <;> first
          | exact rFlag _
          | (apply booleanSelect <;> omega)
          | (have hx : x.val = 0 ∨ x.val = 1 := by omega
             have hy : y.val = 0 ∨ y.val = 1 := by omega
             rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx, hy] <;> decide +kernel)
          | (apply rSatSub <;> decide)
          | (rw [rSatDec] <;> split <;> split <;> omega))
      | skip
    all_goals simp only [scalar, source, Nat.zero_add, Nat.add_zero, mask_mask, rBound, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]
    all_goals first
      | rfl
      | (apply booleanSelect <;> omega)
      | (simp only [Nat.mod_mod] <;> exact rFlag _)
      | (simp only [Nat.mod_mod, rLow] <;> rfl)
      | ((repeat' first | split) <;> first | rfl | omega)
      | (simp only [show y.val ≠ 0 by omega, ite_false, rLow])
      | (rw [rOr] <;> first | rfl | (rw [Nat.or_comm] <;> rfl))
      | (simp only [addImm, signed32, unsigned, sext, mask, modulus, Nat.mod_mod, Int.ofNat_eq_natCast, Int.natCast_pow, Nat.min_def, Nat.max_def] at * <;> (repeat' first | split) <;> omega)
      | ((repeat' first | split) <;> omega)
  rw [← h]
  exact scalar_correct _ _ _ _
#print axioms application
"""
    if post:
        prop = " ∧ ".join(post)
        src += f"""theorem satisfies (x y z : WordR) (s : State) {hypotheses} :
    ∃ v, {correct} image (enter image.entry x.val y.val z.val s) v ∧ ({prop}) := by
  refine ⟨source x y z, application x y z s {' '.join('h'+str(i) for i in range(len(req)))}, ?_⟩
  unfold source
  first | rfl | exact swapped x | ((repeat' first | split) <;> omega) | omega
#print axioms satisfies
"""
    return src + f"end {name}\n"


def prepare():
    pin = (ROOT / "pins.env").read_text().split("RV2LEAN=")[1].strip()
    demand(
        command(["git", "rev-parse", "HEAD"], RV).strip() == pin, "RV2Lean pin mismatch"
    )
    demand(
        not command(
            ["git", "status", "--porcelain", "--untracked-files=no"], RV
        ).strip(),
        "modified RV2Lean checkout",
    )
    command(["lake", "build", "RV2Lean.Layout"], RV, 600)
    sys.path.insert(0, str(RV / "tools"))
    import lift

    return lift


def audit(output, goals):
    for goal in goals:
        m = re.search(
            r"'"
            + re.escape(goal)
            + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            output,
        )
        demand(m, "no dependency audit " + goal + " " + output[-600:])
        if m[1]:
            demand(
                set(re.split(r",\s*", m[1]))
                <= {"propext", "Quot.sound", "Classical.choice"},
                "unexpected dependency " + m[1],
            )


def check(file, goals):
    text = file.read_text()
    demand(
        not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", text),
        "untrusted proof",
    )
    out = command(
        [
            "lake",
            "env",
            "lean",
            "-M" + os.getenv("R2R_LEAN_MEMORY", "1024"),
            "-j" + os.getenv("R2R_LEAN_THREADS", "1"),
            file.resolve(),
        ],
        RV,
        45,
    )
    file.with_suffix(".audit").write_text(out)
    audit(out, goals)


def produce(lift, f, elf, name):
    raw = elf.read_bytes()
    try:
        machine = lift.generate(raw, name, require_scalar=True)
    except ValueError:
        machine = lift.generate(raw, name, state_only=True)
    demand(hashlib.sha256(raw).hexdigest() in machine, "missing digest")
    goals = [name + ".correspondence"]
    if "theorem scalar_correct" in machine:
        goals.append(name + ".scalar_correct")
    machine += "\n" + "\n".join("#print axioms " + g for g in goals) + "\n"
    return machine, goals


def verify(f, elf, lift=None):
    lift = lift or prepare()
    name = "Cert_" + elf.stem
    file = elf.with_name(name + ".lean")
    for ext in (".failure", ".audit", ".lean"):
        file.with_suffix(ext).unlink(missing_ok=True)
    machine, goals = produce(lift, f, elf, name)
    if len(goals) > 1:
        try:
            file.write_text(machine + PRELUDE + bridge(f, name, "C.Image" in machine))
            check(
                file,
                goals
                + [name + ".application"]
                + (
                    [name + ".inhabited"]
                    if "theorem inhabited" in file.read_text()
                    else []
                )
                + (
                    [name + ".satisfies"]
                    if any(k == "ensures" for k, _, _ in f.clauses)
                    else []
                ),
            )
            return "application"
        except (ValueError, subprocess.TimeoutExpired) as err:
            file.with_suffix(".failure").write_text(str(err))
    file.write_text(machine)
    try:
        check(file, goals)
    except (ValueError, subprocess.TimeoutExpired) as err:
        if len(goals) == 1:
            raise
        file.with_suffix(".failure").write_text(str(err))
        machine = lift.generate(elf.read_bytes(), name, state_only=True)
        file.write_text(machine + "\n#print axioms " + goals[0] + "\n")
        check(file, goals[:1])
        return "state"
    return "scalar" if len(goals) > 1 else "state"
