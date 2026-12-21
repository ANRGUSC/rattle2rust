#!/usr/bin/env python3
"""Fresh dual-kernel replay, linked-byte proof, and differential C3 tests."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from check_loop import verify
from original_paths import check_family, original_paths
from firmware import HERE, exercise, window

RATTLE_PIN = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
NAT_SHA = "872ceecbc549e5d691422f8f6f9dd95e5f30c3d42d39f1dcaa2042e3500b38e4"
OPERATIONS = ["std.Nat.◌+◌", "std.Nat.mul_f", "std.Nat.◌*◌"]
FAMILY = "std.Nat.ℕ"
INTERPRETATIONS = {"core:prop-valued-path-motive", "std.Path.ap", "std.Path.refl",
                   "std.Path.sym", "std.Path.◌∙◌", "std.Path.◌≡◌"}
LAWS = ["std.Nat." + n for n in (
    "zero-add", "suc-add", "add_assoc", "add_comm", "zero-mul", "suc-mul",
    "mul_comm", "mul-add", "add-mul",
)]
LEAN = os.environ.get("LEAN", "lean")


def revision(root):
    return subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()


def export(rattle, bridge):
    from antt2lean.source import module
    from antt2lean.translate import translate

    src = rattle / "antt/lib/src/Nat.antt"
    if revision(rattle) != RATTLE_PIN or hashlib.sha256(src.read_bytes()).hexdigest() != NAT_SHA:
        raise ValueError("wrong AnTT revision or Nat source")
    subprocess.run(["git", "-C", rattle, "diff", "--quiet", "HEAD", "--", "antt"], check=True)
    # The module contains only imports. Select the untouched definitions from the
    # mounted std library, with no native arithmetic extension and no new proof.
    imports = "from std.Nat use add-mul, mul-add, add_assoc\n"
    Path("Imports.antt").write_text(imports)
    e = module(imports, rattle / "antt", both=True, extensions=())
    names = [FAMILY] + OPERATIONS + LAWS
    if any(e.assumptions[name] for name in names):
        raise ValueError("assumptions in the AnTT proof chain")
    source, rows = translate(e, names, lean=LEAN, reprove=False, original_names=names)
    interpretations = set()
    for name, row in zip(names, rows, strict=True):
        expected = "definition" if name in OPERATIONS else "proof_term"
        if name == FAMILY:
            expected = "inductive"
            check_family(row)
        if (row["name"] != name or row["status"] != expected or row.get("axioms") != []
                or row["digests"] != e.items[name].digests()):
            raise ValueError(f"original declaration did not replay axiom-free: {row}")
        interpretations.update(row.get("set_level_interpretations", []))
    if interpretations != INTERPRETATIONS:
        raise ValueError(f"unexpected interpretation ledger: {interpretations}")
    Path("NamedPaths.lean").write_text(source)
    original, full, failures = original_paths(e, names, LEAN)
    Path("Source.lean").write_text(original)
    return dict(antt_revision=RATTLE_PIN, nat_sha256=NAT_SHA, export_sha256=e.digest,
                antt2lean_revision=revision(bridge), original_terms=rows, full_path_replay=full,
                strict_closure_failures=failures, interpreted=sorted(interpretations),
                both=True, reprove=False)


def compile_lean(name, required):
    cmd = [LEAN, "-j2", "-o", name + ".olean", name + ".lean"]
    process = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             env={**os.environ, "LEAN_PATH": str(Path.cwd())}, timeout=300)
    output = process.stdout
    Path(name + ".audit").write_text(output)
    if process.returncode:
        raise RuntimeError(output)
    if name == "Stream" and any(mark not in output for mark in (
            "Verified weighted stream references", "Checked nine arithmetic law types")):
        raise ValueError("missing stream proof dependency audit")
    seen = {}
    for symbol, deps in re.findall(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            output):
        if symbol in seen:
            raise ValueError(f"duplicate verdict: {symbol}")
        seen[symbol] = sorted(x.strip() for x in deps.split(",") if x.strip())
    allowed = set() if name in {"Source", "NamedPaths"} else {"propext", "Classical.choice", "Quot.sound"}
    if set(seen) != required or any(set(x) - allowed for x in seen.values()):
        raise ValueError(f"unexpected Lean audit: {seen}")
    return seen


def main():
    rattle = Path(os.environ["RATTLE_DIR"]).resolve()
    bridge = Path(os.environ["ANTT2LEAN_DIR"]).resolve()
    sys.path.insert(0, str(bridge))
    version = subprocess.check_output([LEAN, "--version"], text=True).strip()
    if "version 4.37.1," not in version:
        raise ValueError(version)
    out = Path(tempfile.mkdtemp(prefix="weighted-c3-")).resolve()
    print("Artifacts:", out, flush=True)
    os.chdir(out)
    summary = export(rattle, bridge)
    summary["firmware"] = exercise()
    for item in ("Machine.lean", "Stream.lean", "Window.lean"):
        shutil.copy(HERE / item, ".")
    data = Path("firmware.elf").read_bytes()
    mutant = Path("lost-left.elf").read_bytes()
    images = {
        "weightCode": window(data, "r2r_weighted")[2],
        "advanceCode": window(data, "r2r_advance")[2],
        "changed": window(mutant, "r2r_weighted")[2],
    }
    Path("Image.lean").write_text("".join(
        f"def {key} : List Nat := {list(value)}\n" for key, value in images.items()))
    summary["lean"] = version
    summary["audits"] = {}
    terms = summary["original_terms"]
    source_goals = {"Antt." + row["lean"] for row in terms}
    source_goals.add("Antt." + terms[0]["eliminator"])
    source_goals.update("Antt." + row["lean"] for row in terms[0]["iota_rules"])
    for file, goals in [
        ("NamedPaths", source_goals),
        ("Source", source_goals | {"Antt." + row["lean"] for row in summary["full_path_replay"]
                                  if row["status"] == "definition"}),
        ("Image", set()),
        ("Parsed", set()),
        ("Machine", {"Weighted.decoded", "Weighted.execute", "Weighted.lost_channel"}),
        ("Stream", {"Weighted." + n for n in (
            "encode_value", "value_encode", "add_value", "mul_value", "distribute", "regroup", "matches_parsed",
            "one_reading", "all_streams", "no_wrap", "exact_iff", "split_stream",
        )}),
        ("Window", {"Weighted.Window." + n for n in (
            "exact_budget", "max_contribution", "bound_contribution", "bound_sum",
            "worst_sum", "safe_iff", "tight", "first_overflow", "adc12",
        )}),
    ]:
        audits = compile_lean(file, goals)
        if file == "NamedPaths":
            summary["named_path_audit"] = audits
        else:
            summary["audits"].update(audits)
    Path("report.json").write_text(json.dumps(summary, indent=2) + "\n")
    verify(Path.cwd())
    print("Replayed the original natural type,", len(OPERATIONS), "definitions and", len(LAWS), "original proof terms.")
    print("Checked 20 original declarations including 5 path definitions, 2 sealing tokens unsupported.")
    print("Verified all finite streams in the ABI model.")
    print("Verified tight ADC window and first overflow for arbitrary peak and ticks.")
    print("C3 sample count per image:", len(summary["firmware"]["observations"]))


if __name__ == "__main__":
    main()
