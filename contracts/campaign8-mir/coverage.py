"""Normalization and translation of genuine compiler MIR, per program.

    coverage.py OUT --split development --workers 2 [--only id,id]

Stages, each decided by Lean's kernel and audited for the three standard
axioms: `normalization` (structured MIR with its calls = one call-free total
expression, faults included), `certificate` (the exact ELF bytes = a machine
expression), `totality` and `equivalence` (the two obligations), and
`translation` (runElf image = the compiler's MIR on every register input).
"""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT)]
from adapter import Corpus, Rejected
from r2r.build import build
from r2r.front import parse

ROSTER = ROOT / "contracts/campaign6-evaluation/roster.json"
MODEL = ["contracts/campaign5/Composition.lean", "contracts/campaign6/Symbolic.lean",
         "contracts/campaign6/Source.lean", "contracts/campaign6/StaticLoop.lean",
         "contracts/campaign8-coverage/BvKernelCore.lean", "contracts/campaign8-coverage/BvKernel.lean",
         "contracts/campaign8-coverage/Linear.lean", "contracts/campaign8-coverage/DivMagic.lean",
         "contracts/campaign8-mir/MirV2.lean", "contracts/campaign8-mir/NormalizeV2.lean",
         "contracts/campaign8-mir/TranslateV2.lean", "contracts/campaign8-mir/ProveV2.lean"]
STAGES = ("adapter", "normalization", "elf", "certificate", "totality", "equivalence", "translation")
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
LEAN = os.getenv("LEAN", "lean")
FUEL = 512
OPEN = "open Campaign6 Campaign8.Mir\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(obj, path):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def lean(work, model, name, text, timeout):
    """Compile one module; returns (exit, log). 124 is a timeout."""
    (work / (name + ".lean")).write_text(text)
    env = {**os.environ, "LEAN_PATH": f"{model}{os.pathsep}{work}"}
    start = time.monotonic()
    try:
        p = subprocess.run([LEAN, "-M", "6000", "-o", name + ".olean", name + ".lean"], cwd=work, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        rc, log = p.returncode, p.stdout
    except subprocess.TimeoutExpired as err:
        rc, log = 124, (err.stdout or b"").decode(errors="replace") + "\nprocess timeout\n"
    (work / (name + ".log")).write_text(log + f"\nseconds {time.monotonic() - start:.1f}\n")
    return rc, log


def audited(rc, log, *names):
    """Kernel status of theorems whose axioms the log prints."""
    if rc:
        return {"status": "timeout" if rc == 124 else "failed",
                "reason": next((x.strip()[:300] for x in log.splitlines() if "error" in x), "timeout")}
    found = {m[1]: set(filter(None, (m[2] or "").replace("\n", "").replace(" ", "").split(","))) for m in re.finditer(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)}
    axioms = set().union(*(found.get(n, {"missing audit"}) for n in names))
    return {"status": "kernel" if axioms <= FOUNDATIONS else "axiom-rejected", "axioms": sorted(axioms)}


def grab(log, key):
    m = re.search(rf'"{key}=(.*?)"$', log, re.M | re.S)
    return m and m[1].replace("\n", "")


def evaluate(job):
    row, out, model, limit = job
    work = out / row["id"]
    work.mkdir()
    result = {k: row[k] for k in ("id", "category", "split", "symbol", "source")}
    result.update({s: {"status": "not-run"} for s in STAGES})
    # The genuine MIR of the function and of everything it calls.
    try:
        record, program = Corpus().program(row["source"], row["symbol"])
        result["adapter"] = {"status": "accepted", **record}
        n = record["parameters"]
    except Rejected as err:
        result["adapter"] = {"status": "rejected", "reason": str(err)}
        n = None
    if n is not None:
        rc, log = lean(work, model, "Program", f"import ProveV2\n{OPEN}"
                       f"def program : List Fn := {program}\n"
                       f"#eval match normalize program (params {n}) u32 with\n"
                       '  | some x => "OK=" ++ x.ok.text ++ "|" ++ x.val.text\n  | none => "NONE"\n', limit)
        text = grab(log, "OK")
        if rc or not text:
            result["normalization"] = {"status": "rejected", "reason": "may read an unassigned local or run off the end"
                                       if '"NONE"' in log else audited(rc or 1, log)["reason"]}
        else:
            ok, val = text.split("|")
            rc, log = lean(work, model, "Normal", f"import Program\n{OPEN}"
                           f"def nf : Sym u32 := ⟨{ok},\n  {val}⟩\n"
                           f"theorem normal : normalize program (params {n}) u32 = some nf := by kernel_rfl\n"
                           f"/-- Structured MIR with its calls equals the normal form on every input. -/\n"
                           "theorem structured_eq_normalized (ρ : Inputs) :\n"
                           f"    runProgram program u32 (evalSArgs ρ (inputArgs (params {n}))) = nf.run ρ :=\n"
                           "  normalize_correct _ _ _ _ normal ρ\n"
                           "#print axioms structured_eq_normalized\n", limit)
            result["normalization"] = audited(rc, log, "structured_eq_normalized")
    # The exact linked ELF, built as campaign6-evaluation does.
    function, = [f for f in parse((ROOT / row["source"]).read_text()) if f.name == row["symbol"]]
    elf = build([function], work / "build", "rv32im")[function.name]
    result["elf"] = {"status": "built", "sha256": sha(elf.read_bytes()), "bytes": elf.stat().st_size}
    rc, log = lean(work, model, "Image", f"import ProveV2\n{OPEN}open Lean in\n"
                   'elab "linked_image" : term => do\n'
                   f'  let data := (← IO.FS.readBinFile "{elf.relative_to(work)}").data.toList\n'
                   "  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))\n"
                   "def image : List Nat := linked_image\n"
                   f"#eval match boundedCertificate image {FUEL} with\n"
                   '  | some e => "CERT=" ++ leanExpr e\n'
                   '  | none => match (do Campaign5.words (← Campaign5.selectCode image)) with\n'
                   '    | none => "REJECT=not a leaf code image"\n'
                   "    | some ws => match ws.zipIdx.find? (fun (w,pc) => (decode pc w).isNone) with\n"
                   '      | some (w,_) => "REJECT=unsupported instruction " ++ toString w\n'
                   '      | none => "REJECT=no bounded certificate"\n', limit)
    cert = grab(log, "CERT")
    if not cert:
        result["certificate"] = {"status": "rejected", "reason": grab(log, "REJECT") or audited(rc or 1, log)["reason"]}
    else:
        rc, log = lean(work, model, "Machine", f"import Image\n{OPEN}def cert : Campaign6.Expr := {cert}\n"
                       f"theorem machine : boundedCertificate image {FUEL} = some cert := by kernel_rfl\n"
                       "#print axioms machine\n", limit)
        result["certificate"] = audited(rc, log, "machine")
    if result["normalization"]["status"] == "kernel":
        rc, log = lean(work, model, "Total", f"import Normal\n{OPEN}"
                       "theorem total (r : RegFile) : nf.ok.eval (regInputs r) = true := by\n"
                       "  mir_total nf\n#print axioms total\n", limit)
        result["totality"] = audited(rc, log, "total")
        if result["certificate"]["status"] == "kernel":
            rc, log = lean(work, model, "Equal", f"import Normal\nimport Machine\n{OPEN}"
                           "theorem equal (r : RegFile) : Campaign6.eval r cert = nf.val.eval (regInputs r) := by\n"
                           "  mir_equal cert nf\n#print axioms equal\n", limit)
            result["equivalence"] = audited(rc, log, "equal")
    if result["totality"]["status"] == result["equivalence"]["status"] == "kernel":
        rc, log = lean(work, model, "Translation", f"import Total\nimport Equal\n{OPEN}"
                       f"theorem translation (r : RegFile) :\n"
                       f"    runElf image {FUEL} r = runProgram program u32 (regArgs {n} r) :=\n"
                       f"  mir_to_elf program {n} nf cert image {FUEL} normal machine total equal r\n"
                       f"theorem defined (r : RegFile) : ∃ v, runElf image {FUEL} r = some v := by\n"
                       f"  rw [translation]; exact mir_total program {n} nf normal total r\n"
                       "#print axioms translation\n#print axioms defined\n", limit)
        result["translation"] = audited(rc, log, "translation", "defined")
    else:
        result["translation"] = {"status": "blocked"}
    dump(result, work / "result.json")
    return result


def summary(rows):
    return {s: dict(sorted(collections.Counter(r[s]["status"] for r in rows).items())) for s in STAGES}


def build_model(out):
    model = out / "model"
    model.mkdir()
    for path in MODEL:
        rc, log = lean(model, model, Path(path).stem, (ROOT / path).read_text(), 900)
        if rc or "sorryAx" in log or "_native" in log:
            raise RuntimeError(f"model proof failed: {path}\n{log[-3000:]}")
    return model


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--split", required=True, choices=["development", "held-out"])
    p.add_argument("--implementation", help="frozen commit; required for the held-out split")
    p.add_argument("--only", help="comma-separated development ids")
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--check", type=Path, help="fail unless every stage status and hash equals this report")
    p.add_argument("--timeout", type=int, default=300, help="seconds per Lean run")
    a = p.parse_args()
    if a.split == "held-out" and (not a.implementation or a.only):
        p.error("the held-out split needs --implementation and runs whole")
    out = a.out.resolve()
    out.mkdir(parents=True)
    paths = MODEL + [str(ROSTER.relative_to(ROOT)), "rust-toolchain", "r2r/front.py", "r2r/semantics.py", "r2r/rust.py", "r2r/build.py",
                     "contracts/campaign8-mir/adapter.py", "contracts/campaign8-mir/coverage.py"]
    paths += sorted(str(x.relative_to(ROOT)) for x in (HERE / "snapshots").iterdir())
    hashes = {x: sha((ROOT / x).read_bytes()) for x in paths}
    if a.implementation:
        for x, digest in hashes.items():
            if sha(subprocess.check_output(["git", "show", f"{a.implementation}:{x}"], cwd=ROOT)) != digest:
                raise SystemExit("implementation drift: " + x)
    rows = [r for r in json.loads(ROSTER.read_text())["programs"] if r["split"] == a.split
            and (not a.only or r["id"] in a.only.split(","))]
    model = build_model(out)
    results = []
    with ProcessPoolExecutor(a.workers) as pool:
        for f in as_completed([pool.submit(evaluate, (r, out, model, a.timeout)) for r in rows]):
            results.append(f.result())
            r = results[-1]
            print(r["id"], *(r[s]["status"] for s in STAGES), flush=True)
            dump({"split": a.split, "implementation": a.implementation or "development-unfrozen",
                  "implementation_sha256": hashes, "fuel": FUEL, "timeout_seconds": a.timeout,
                  "summary": summary(results), "rows": sorted(results, key=lambda r: (r["category"], r["id"]))},
                 out / "report.json")
    print(json.dumps(summary(results), indent=1))
    if a.check:
        keep = lambda r: {"id": r["id"], "elf": r["elf"].get("sha256"), "bodies": r["adapter"].get("bodies_sha256"),
                          **{s: r[s]["status"] for s in STAGES}}
        want = {r["id"]: keep(r) for r in json.loads(a.check.read_text())["rows"]}
        bad = [i for i, r in ((r["id"], keep(r)) for r in results) if want[i] != r]
        if bad or len(want) != len(results):
            raise SystemExit(f"differs from {a.check}: {bad}")
        print("same statuses and hashes as", a.check.name)


if __name__ == "__main__":
    main()
