"""A closed, fail-closed importer for the two sensor clauses. No solver fallback."""
from dataclasses import replace
import hashlib
import json
from pathlib import Path

from r2r.front import parse
from obligations import projection, PIN

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "src/lib.rt"
# Exactly these two equations are accepted. Each modulo must have an explicit
# base and exponent. Disallow every other token before rendering Lean source.
EQUATIONS = {
    "weighted": "(((left+right)%2^32)*count)%2^32",
    "advance": "(total+amount)%2^32",
}


def lower(source, reference):
    functions = parse(source)
    if [f.name for f in functions] != list(EQUATIONS):
        raise ValueError("sensor function roster")
    out = ["namespace Sensor"]
    bodies = []
    for fn, original in zip(functions, parse(reference), strict=True):
        body = replace(fn, clauses=[], src=original.src)
        if (body != original or list(fn.args) != list(original.args)
                or fn.attrs != ["total"] or len(fn.clauses) != 1):
            raise ValueError(f"{fn.name}: domain, attribute, signature or body changed")
        kind, label, clause = fn.clauses[0]
        tokens = clause.split()
        if (kind != "ensures" or label or tokens[:2] != ["result", "≡"]
                or "".join(tokens[2:]) != EQUATIONS[fn.name]
                or not set(tokens[2:]) <= set(fn.args) | set("()+*%^") | {"2", "32"}):
            raise ValueError(f"{fn.name}: unexpected postcondition")
        # Keep arithmetic in Nat, even if an intermediate overflows u32.
        expr = " ".join(tokens[2:]).replace("% 2 ^ 32", "% (2 ^ 32)")
        out.append(f"def {fn.name}Spec ({' '.join(fn.args)} : Nat) : Nat := {expr}")
        bodies.append(replace(fn, clauses=[]))
    out.extend(projection(source.encode(), functions))
    return bodies, "\n".join(out + ["end Sensor", ""])


def render(reference):
    data = SOURCE.read_bytes()
    source = data.decode("utf8")
    bodies, lean = lower(source, reference)
    failures = {}
    for name, before, after in [
            ("stronger-domain", "ensures", "requires { left ≡ right } ensures"),
            ("wrong-operator", "* count", "+ count"),
            ("wrong-modulus", "^ 32", "^ 31"),
            ("wrong-body", "wrapping_mul", "wrapping_add"),
            ("missing-total", "#[total]", ""),
            ("wrong-result", "result ≡", "left ≡"),
            ("reordered", "left: u32, right: u32", "right: u32, left: u32")]:
        try:
            lower(source.replace(before, after, 1), reference)
        except ValueError as exc:
            failures[name] = str(exc)
        else:
            raise RuntimeError(f"accepted mutant: {name}")
    Path("Predicates.lean").write_text(lean)
    Path("sensor.json").write_text(json.dumps(dict(
        obligations_sha256=PIN,
        source_sha256=hashlib.sha256(data).hexdigest(),
        predicates_sha256=hashlib.sha256(lean.encode()).hexdigest(),
        rejected=failures), indent=2) + "\n")
    return bodies
