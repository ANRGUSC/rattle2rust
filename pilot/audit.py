"""Check the pinned pilot's theorem statements and dependency reports."""
from pathlib import Path
import re

lean = Path("lean.log").read_text()
for name in ("Pilot.checks", "Pilot.checks_direct"):
    if f"'{name}' does not depend on any axioms" not in lean:
        raise SystemExit(f"Unexpected Lean axioms for {name}")
if "PASSED: 17 of 17 declarations" not in Path("translation.log").read_text():
    raise SystemExit("Expected complete translation of the pinned pilot")

report = Path("bridge.log").read_text()
for line in ("kernel: new", "kernel: proved", "passed"):
    if line not in report.splitlines():
        raise SystemExit(f"Missing kernel result {line!r}")
native = "1c77f515973fdad3d36a88c3d9d9f925b010ac1a441440ce498a3839215d73a5"
lem = '"Prim.Axiom.lem"'
expected = {
    "ml.Pilot.checks": ("e4ed35002988568abcccf6e50bfc3126f72d5efe0e7b16ea27c841c0e9f18ad2", lem),
    "ml.Pilot.checks_direct": ("bb15953855d667a7a0e6f85b95977d915913909746f45a5216481389b7bae4fc", "none"),
    "pilot.by_rewrite": (native, lem),
    "pilot.by_reduction": (native, "none"),
    "pilot.contract_checks": ("cee9699990bbe1d70f0e076c6e6a790e00137ccf2f967bd3a9440e40a30ca30f", "none"),
}
for name, (digest, axioms) in expected.items():
    pattern = (
        rf'^-- content hash of the statement of "{re.escape(name)}": {digest}; 0 level parameters\n'
        rf'-- it rests on .*?axioms: {re.escape(axioms)}$'
    )
    match = re.search(pattern, report, re.MULTILINE)
    if not match:
        raise SystemExit(f"Missing or changed statement or axiom set for {name}")
    print(match.group())
print("Arithmetic pilot passed including the negative control")
