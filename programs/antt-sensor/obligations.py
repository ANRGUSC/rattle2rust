"""Import the u32 value projections of two compiler-printed return goals."""
import hashlib
import json
from pathlib import Path
import re

PATH = Path(__file__).with_name("obligations.json")
PIN = "3fbb314867ca777361e5814d04b4364524430037c7b339c99236c03d87d03e33"


def projection(data, functions):
    raw = PATH.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError("producer obligation snapshot changed")
    doc = json.loads(raw)
    if hashlib.sha256(data).hexdigest() != doc["source_sha256"]:
        raise ValueError("different obligation source")
    out = []
    for fn in functions:
        args = list(fn.args)
        call, params, bounds, *steps, goal = doc[fn.name]
        if (call != "this-call : ThisCall" or
                params != "args : { " + "".join(f"{p} : ℕ; " for p in args) + "}" or
                bounds != "ranges : { " + "".join(f"{p} : args.{p} < (2 ^ 32); " for p in args) + "}"):
            raise ValueError("argument domain differs from the exported obligation")
        env = {"args." + p: p for p in args}
        for step in steps:
            primitive, operator, lhs, rhs, result = re.fullmatch(
                r"(wrapping_add|wrapping_mul) : \{ result : ℕ; ensures : ⟦value : "
                r"\$at usize_bits λ bits\. result ≡ \(self ([+*]) other\) % 2 \^ bits; .+⟧ "
                r"where self = ([\w.]+), other = ([\w.]+), result = ([\w.]+); "
                r"range : [\w.]+ < \(2 \^ 32\); \}", step).groups()
            if result != primitive + ".result" or result in env:
                raise ValueError("invalid primitive result binding")
            env[result] = f"(({env[lhs]} {operator} {env[rhs]}) % (2 ^ 32))"
        line, expr, bindings = re.fullmatch(
            r"goal returns, line (\d+) : ⟦(.+)⟧ where (.+)", goal).groups()
        operator = "wrapping_mul" if fn.name == "weighted" else "wrapping_add"
        if (expr.split()[:2] != ["result", "≡"] or
                "".join(expr.split()) != "".join(fn.clauses[0][2].split()) or
                operator not in data.decode().splitlines()[int(line)-1] or
                bindings != "".join(f"{p} = args.{p}, " for p in args) + f"result = {operator}.result"):
            raise ValueError("return goal disagrees with current source")
        out.append(f"def {fn.name}Producer ({' '.join(args)} : Nat) : Nat := {env[operator + '.result']}")
    return out
