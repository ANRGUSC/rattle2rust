#!/usr/bin/env python3
"""Bind the checked original std.Nat subtraction witness to the RV32 windows."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from antt2lean.cli import dependency_order, original_failures
from antt2lean.source import module
from antt2lean.translate import translate

HERE = Path(__file__).resolve().parent
NAT_SHA = "872ceecbc549e5d691422f8f6f9dd95e5f30c3d42d39f1dcaa2042e3500b38e4"
# Ordered declaration-message hashes from the independently exported native
# library and Rattle compiler lists. Sort by kernel name, ignoring session IDs.
CLOSURE_SHA = "5c900f53463a51217627bbcfedeb8a8c1ad50ee86ab2a1af7c3059da2e8daac8"
PROOF = "std.Nat.sub-le"
RELATION = "callerbridge.rel"
GOALS = {
    "OrigBridge." + goal for goal in (
        "value_encode", "encode_value", "value_pred", "value_minus",
        "order_sound", "order_complete", "exact_predicate", "selected_math",
        "source_bound", "source_index", "exported_lower_bound", "exported_caller_bound",
        "exported_loaded", "exported_parted", "exported_guarded",
        "parted_capacity", "strengthened_disagrees",
    )
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_rows(rows, names):
    if [row["name"] for row in rows] != names:
        raise ValueError("translation inventory diverged from source closure")
    failures = original_failures(rows)
    if failures:
        raise ValueError(f"substitution or incomplete original replay: {failures}")
    expected = {"Prim.Id": 1, "std.Nat.ℕ": 2, "std.Nat.◌≤◌": 2}
    for row in rows:
        name = row["name"]
        kind = "inductive" if name in expected else "definition"
        if row["status"] != kind or row["axioms"]:
            raise ValueError(f"unexpected status or axiom: {row}")
        if kind == "inductive":
            rules = row.get("iota_rules", [])
            recursors = row.get("eliminators", [])
            if (len(rules) != expected[name] or len(recursors) != 1
                    or any(aux["axioms"] for aux in rules + recursors)):
                raise ValueError(f"incomplete original computation evidence: {row}")


def audit(text, *, references=True):
    if references and "Checked source and machine proof references" not in text:
        raise ValueError("missing Lean proof reference audit")
    seen = {}
    for name, deps in re.findall(
            r"'(OrigBridge\.\w+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            text):
        axioms = {x.strip() for x in deps.split(",") if x.strip()}
        if name in seen or axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"unexpected axiom verdict for {name}: {axioms}")
        seen[name] = sorted(axioms)
    if set(seen) != GOALS:
        raise ValueError(f"cross-language audit incomplete: {text}")
    return seen


def check_detached(out, lean, env):
    """An equally true Lean-only argument must fail specifically the source check."""
    joined = (out / "Join.lean").read_text()
    start = joined.index("  have e :", joined.index("theorem source_bound"))
    end = joined.index("\ntheorem source_index", start)
    substitute = "  exact (exact_predicate _ _).mpr (RattleCaller.lower_bound high row)\n"
    (out / "Detached.lean").write_text(joined[:start] + substitute + joined[end:])
    proc = subprocess.run([lean, "-j1", "--json", "Detached.lean"], cwd=out, env=env,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / "detached.audit").write_text(proc.stdout)
    messages = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
    errors = [msg["data"] for msg in messages if msg["severity"] == "error"]
    expected = "missing proof edge OrigBridge.source_bound to Antt.dstd_2e_Nat_2e_sub_2d_le"
    if proc.returncode != 1 or errors != [expected]:
        raise ValueError(f"unexpected detached proof verdict: {proc.stdout}")
    audit("\n".join(m["data"] for m in messages if m["severity"] == "information"),
          references=False)


def run(out):
    for stale in ("antt-replay.json", "join.audit", "detached.audit", "Exported.olean"):
        (out / stale).unlink(missing_ok=True)
    lean = os.environ.get("LEAN", "lean")
    upstream = Path(os.environ["RATTLE_DIR"]).resolve() / "antt"
    if digest(upstream / "lib/src/Nat.antt") != NAT_SHA:
        raise ValueError("upstream arithmetic source changed")
    edges = json.loads((out / "edges.json").read_text())
    if edges["elf_sha256"] != digest(out / "shape.elf"):
        raise ValueError("edge audit concerns a different ELF")
    if (set(edges["windows"]) != {"was_loaded_alone", "lower_row", "is_parted", "is_parted_guard"}
            or not {"loaded_edge", "parted_edge", "guarded_edge"} <= set(edges["goals"])):
        raise ValueError("incomplete edge audit")
    for name in ("Caller.lean", "Edges.lean", "Guard.lean"):
        if (out / name).read_bytes() != (HERE / name).read_bytes():
            raise ValueError(f"machine model changed since replay: {name}")
    clause = (out / "original-clause.txt").read_text().strip()
    expr = re.fullmatch(r"ensures \{ (.+) \}", clause)
    if expr is None or expr[1] != "result ≤ row":
        raise ValueError("original postcondition missing or changed")
    # Only the isolated postcondition is authored here. The recursive witness
    # and all of its dependencies come from the unmodified upstream library.
    text = f"""from std.Nat use ℕ, ◌≤◌, sub-le

abbrev pub rel : ℕ → ℕ → Type 0
rel row result = {expr[1]}
"""
    (out / "OriginalBound.antt").write_text(text)
    export = module(text, upstream, both=True, name="callerbridge", extensions=())
    names = dependency_order(export, [RELATION, PROOF])
    closure = dependency_order(export, [PROOF])
    inventory = json.dumps({n: export.items[n].digests() for n in closure},
                           sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(inventory).hexdigest() != CLOSURE_SHA:
        raise ValueError("upstream proof closure changed")
    if set(names) != set(closure) | {RELATION} or any(export.assumptions[n] for n in names):
        raise ValueError("incomplete or assumption-dependent source closure")
    source, rows = translate(export, names, lean=lean, reprove=False, original_names=names)
    check_rows(rows, names)
    (out / "Exported.lean").write_text(source)
    (out / "Join.lean").write_bytes((HERE / "Join.lean").read_bytes())
    env = {**os.environ, "LEAN_PATH": str(out)}
    subprocess.run([lean, "-j1", "-o", "Exported.olean", "Exported.lean"],
                   cwd=out, env=env, check=True)
    checked = subprocess.run([lean, "-j1", "Join.lean"], cwd=out, env=env,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / "join.audit").write_text(checked.stdout)
    if checked.returncode:
        raise RuntimeError(checked.stdout)
    seen = audit(checked.stdout)
    check_detached(out, lean, env)
    summary = {
        "antt_both": True, "antt_export_sha256": export.digest,
        "export_clean": bool(export.clean), "selected_assumptions": [],
        "original_clause_sha256": hashlib.sha256(clause.encode()).hexdigest(),
        "upstream_nat_sha256": NAT_SHA, "upstream_proof": PROOF,
        "original_proof_closure": closure, "proof_closure_sha256": CLOSURE_SHA,
        "translations": rows, "reprove": False, "interpreted_names": [],
        "lean_join_theorems": sorted(seen), "lean_join_axioms": seen,
        "artifacts": {file: digest(out / file) for file in (
            "Caller.lean", "Edges.lean", "Guard.lean", "Exported.lean", "Join.lean",
            "firmware.elf", "shape.elf", "edges.json",
        )},
        "detached_lean_proof_rejected": True, "whole_crate_transport_claimed": False,
    }
    (out / "antt-replay.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(checked.stdout, end="")


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
