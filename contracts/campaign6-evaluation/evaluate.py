"""Run frozen Campaign 6 corpus with explicit per-stage provenance.

Only foundational-axiom Lean source-to-ELF theorems count as composed proofs.
A native LRAT result, QEMU, and the scalar AST export are distinct evidence.
"""
from __future__ import annotations
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from r2r.front import E, U, B, parse
from r2r.build import build, code, vectors, qemu
from freeze import validate
sys.path.insert(0, str(HERE.parent / "campaign8-coverage"))
import export_spec

BASE = "bd983e83595da06ed754fb22a3dc4ac30e083dc8"
FUEL = 512
CASE_COUNT = 96
MODEL_PATHS = [
    "contracts/campaign5/Composition.lean",
    "contracts/campaign6/Symbolic.lean",
    "contracts/campaign6/Source.lean",
    "contracts/campaign6/StaticLoop.lean",
    "contracts/campaign6-evaluation/ScalarSource.lean",
    "contracts/campaign8-coverage/BvKernelCore.lean",
    "contracts/campaign8-coverage/BvKernel.lean",
    "contracts/campaign8-coverage/Linear.lean",
    "contracts/campaign8-coverage/DivMagic.lean",
    "contracts/campaign8-coverage/EvalRules.lean",
]
SOURCE_MAP = {
    "+": "add", "-": "sub", "*": "mul",
    "wrapping_add": "wrapAdd", "wrapping_sub": "wrapSub", "wrapping_mul": "wrapMul",
    "/": "div", "%": "rem", "min": "min", "max": "max",
    "saturating_add": "satAdd", "saturating_sub": "satSub",
    "abs_diff": "absDiff", "midpoint": "midpoint", "&": "band", "|": "bor", "^": "xor",
    "<<": "shl", ">>": "shr", "wrapping_shl": "wrapShl", "wrapping_shr": "wrapShr",
    "rotate_left": "rotateLeft", "rotate_right": "rotateRight",
    "==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge",
    "&&": "land", "||": "lor",
}
MODEL_MODULES = [Path(p).stem for p in MODEL_PATHS]
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
LEAN = os.getenv("LEAN", "lean")
OPTIONS = """set_option maxRecDepth 32000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
"""
# `bv_kernel` replaces `bv_decide`: its SAT refutation is checked by the kernel
# itself, so no native axiom appears. The algebraic route is the fallback.
SIMP = """simp [src, value, defined, sourceBin, opDefined, truth, boolean,
    cert, Campaign6.eval, Campaign6.bin, Campaign6.cmp,
    BitVec.add_comm, BitVec.mul_comm, BitVec.xor_comm, BitVec.and_comm,
    BitVec.or_comm, BitVec.xor_assoc, BitVec.sub_eq_add_neg] <;> first | omega | grind"""
TACTIC = f"""  first
  | (open_eval [src, cert] <;> bv_kernel_div)
  | (open_eval [src, cert] <;> bv_kernel_ac)
  | ({SIMP})
"""
SOURCE_TACTIC = TACTIC.replace("    cert, Campaign6.eval, Campaign6.bin, Campaign6.cmp,\n", "").replace("[src, cert]", "[src]")
PROPERTY_TACTIC = """  first
  | ((open_eval [src]; simp only [spec]) <;> first | bv_kernel_div | bv_kernel_ac)
  | ((open_eval [src]; simp only [spec]) <;> first | omega | grind)
"""


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(obj, path):
    path.write_text(json.dumps(obj, sort_keys=True, indent=2) + "\n")


def ast(e):
    return {"op": e.op, "type": e.ty, "args": [ast(x) if isinstance(x, E) else x for x in e.args]}


def source_term(e, args):
    if e.op == "var":
        assert e.ty == U and e.args[0] in args
        return f"(.arg {args[e.args[0]]})"
    if e.op == "num":
        assert e.ty == U and 0 <= e.args[0] < 2**32
        return f"(.word {e.args[0]})"
    if e.op == "bool":
        assert e.ty == B and type(e.args[0]) is bool
        return f"(.flag {str(e.args[0]).lower()})"
    if e.op == "!":
        assert len(e.args) == 1 and e.args[0].ty == e.ty
        return f"(.unaryNot {str(e.ty == B).lower()} {source_term(e.args[0], args)})"
    if e.op in ("seq", "array"):
        assert e.args and e.ty == e.args[-1].ty
        terms = [source_term(a, args) for a in e.args]
        result = terms[-1]
        for term in reversed(terms[:-1]):
            result = f"(.seq {term} {result})"
        return result
    if e.op == "if":
        c, x, y = e.args
        assert c.ty == B and x.ty == y.ty == e.ty
        return f"(.select {source_term(c,args)} {source_term(x,args)} {source_term(y,args)})"
    if e.op not in SOURCE_MAP:
        raise ValueError("unsupported scalar source operator " + e.op)
    x, y = e.args
    if e.op in ("&&", "||"):
        assert x.ty == y.ty == e.ty == B
    elif e.op in ("==", "!="):
        assert x.ty == y.ty and e.ty == B
    elif e.op in ("<", "<=", ">", ">="):
        assert x.ty == y.ty == U and e.ty == B
    else:
        assert x.ty == y.ty == e.ty == U
    return f"(.binary .{SOURCE_MAP[e.op]} {source_term(x,args)} {source_term(y,args)})"


def command(args, cwd, env=None, timeout=60):
    try:
        p = subprocess.run(list(map(str,args)), cwd=cwd, env=env, text=True,
                           capture_output=True, timeout=timeout, check=False)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired as err:
        a = err.stdout or b""
        b = err.stderr or b""
        if isinstance(a, str): a = a.encode()
        if isinstance(b, str): b = b.encode()
        return 124, (a+b).decode(errors="replace") + "\nprocess timeout\n"


def lean_run(work, model, filename, module=False, timeout=180):
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(model), str(work)))}
    args = [LEAN, "-M", "5000"]
    if module:
        args += ["-o", filename.removesuffix(".lean") + ".olean"]
    args += ["./" + filename]
    rc, log = command(args, work, env, timeout)
    (work / (filename + ".log")).write_text(log)
    return rc, log


def proof_result(rc, log, names):
    matches = dict()
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.S):
        matches[m[1]] = set(x.strip() for x in (m[2] or "").split(",") if x.strip())
    if rc:
        # Full exact logs are retained in artifact, summary is bounded.
        return {"status": "timeout" if rc == 124 else "lean-failed",
                "reason": next((x.strip()[:380] for x in log.splitlines() if "error:" in x or "timeout" in x), "Lean nonzero exit")}
    axioms = set().union(*(matches.get(n, {"MISSING_AUDIT"}) for n in names))
    if axioms <= FOUNDATIONS:
        return {"status": "kernel", "axioms": sorted(axioms)}
    if all("._native.bv_decide." in a for a in axioms - FOUNDATIONS):
        return {"status": "native-lrat-only", "axioms": sorted(axioms)}
    return {"status": "axiom-rejected", "axioms": sorted(axioms)}


def reason(err):
    return f"{type(err).__name__}: {err}"[:500]


def evaluate(job):
    row, target, model = job
    target.mkdir()
    result = {k: row[k] for k in ("id", "category", "split", "source", "symbol")}
    result.update({k: {"status": "not-run"} for k in (
        "parse", "scalar_export", "elf", "qemu", "source_totality", "machine_certificate",
        "expression_equivalence", "composition", "contract_export", "property")})
    raw = (ROOT / row["source"]).read_bytes()
    result["source_sha256"] = sha(raw)
    try:
        fs = {f.name: f for f in parse(raw.decode())}
        f = fs[row["symbol"]]
        assert f.ret == U and list(f.args.values()) == [U]*len(f.args) and not f.clauses
        result["parse"] = {"status": "passed", "args": list(f.args)}
    except Exception as err:
        result["parse"] = {"status": "rejected", "reason": reason(err)}
        return result

    try:
        exported = {"schema": 1, "source_sha256": result["source_sha256"],
                    "symbol": f.name, "arguments": list(f.args.items()), "return_type": f.ret, "body": ast(f.body)}
        dump(exported, target / "scalar-ast.json")
        src_term = source_term(f.body, {x: 10+i for i,x in enumerate(f.args)})
        (target / "Scalar.lean").write_text(
            "import ScalarSource\nopen Campaign6 Campaign6.Evaluation\n" + OPTIONS +
            f"def src : SourceExpr := {src_term}\n")
        result["scalar_export"] = {"status": "passed", "ast_sha256": sha((target/"scalar-ast.json").read_bytes()),
                                   "lean_sha256": sha((target/"Scalar.lean").read_bytes())}
    except Exception as err:
        result["scalar_export"] = {"status": "rejected", "reason": reason(err)}
        return result

    try:
        elf = build([f], target/"build", "rv32im")[f.name]
        _, text = code(elf)
        result["elf"] = {"status": "passed", "sha256": sha(elf.read_bytes()),
                         "rust_sha256": sha((elf.parent/"program.rs").read_bytes()), "bytes": len(text)}
    except Exception as err:
        result["elf"] = {"status": "rejected", "reason": reason(err)}
        elf = None
    if elf is not None:
        try:
            cases = vectors(f, CASE_COUNT)
            trials = qemu(elf, cases, "rv32im")
            result["qemu"] = {"status": "passed", "cases": trials}
        except Exception as err:
            result["qemu"] = {"status": "rejected", "reason": reason(err)}

    # Source proof and machine proof are separate statuses; a decoder problem
    # must not erase the actual source totality outcome.
    rc, log = lean_run(target, model, "Scalar.lean", module=True)
    if rc:
        result["source_totality"] = proof_result(rc, log, ["src_total"])
    else:
        (target/"Safety.lean").write_text(
            "import Scalar\nimport EvalRules\nopen Campaign6 Campaign6.Evaluation\n" + OPTIONS +
            "theorem src_total (r : RegFile) : defined r src = true := by\n" + SOURCE_TACTIC +
            "#print axioms src_total\n")
        rc, log = lean_run(target, model, "Safety.lean", module=True)
        result["source_totality"] = proof_result(rc, log, ["src_total"])
    if elf is None:
        return result

    relative = elf.relative_to(target).as_posix()
    (target/"Image.lean").write_text(
        "import ScalarSource\nopen Campaign6\n" + OPTIONS + "open Lean in\n" +
        'elab "linked_image" : term => do\n' +
        f'  let data := (← IO.FS.readBinFile "{relative}").data.toList\n' +
        '  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))\n' +
        'def image : List Nat := linked_image\n' +
        'def diagnose : String :=\n'
        '  match Campaign5.selectCode image with\n'
        '  | none => "elf-selector-rejected"\n'
        '  | some b => match Campaign5.words b with\n'
        '    | none => "word-decoder-rejected"\n'
        '    | some ws => match (ws.zipIdx).find? (fun (w,pc) => (decode pc w).isNone) with\n'
        '      | some (w,pc) => "unsupported-word pc=" ++ toString (pc*4) ++ " word=" ++ toString w\n'
        '      | none => "symbolic-certificate-rejected"\n'
        f'#eval match boundedCertificate image {FUEL} with\n'
        '  | some e => "CERT=" ++ leanExpr e\n'
        '  | none => "REJECT=" ++ diagnose\n')
    rc, log = lean_run(target, model, "Image.lean", module=True)
    if rc:
        result["machine_certificate"] = proof_result(rc, log, ["machine_accept"])
        return result
    m = re.search(r'"CERT=(.+)"', log)
    if not m:
        msg = re.search(r'"REJECT=(.+)"', log)
        result["machine_certificate"] = {"status": "rejected", "reason": msg[1] if msg else "no derived certificate"}
        return result
    cert = m[1]
    (target/"Machine.lean").write_text(
        "import Image\nopen Campaign6\n" + OPTIONS + f"def cert : Expr := {cert}\n" +
        f"theorem machine_accept : boundedCertificate image {FUEL} = some cert := by rfl\n" +
        f"theorem machine_universal (r : RegFile) : runElf image {FUEL} r = some (eval r cert) :=\n"
        f"  certified_bounded_elf image {FUEL} cert machine_accept r\n"
        "#print axioms machine_accept\n#print axioms machine_universal\n")
    rc, log = lean_run(target, model, "Machine.lean", module=True)
    result["machine_certificate"] = proof_result(rc, log, ["machine_accept","machine_universal"])
    if result["machine_certificate"]["status"] != "kernel" or not (target/"Scalar.olean").exists():
        return result
    result["machine_certificate"]["expression_sha256"] = sha(cert.encode())
    (target/"Equiv.lean").write_text(
        "import Scalar\nimport Machine\nimport EvalRules\nopen Campaign6 Campaign6.Evaluation\n" + OPTIONS +
        "theorem source_equivalence (r : RegFile) : Campaign6.eval r cert = value r src := by\n" +
        TACTIC + "#print axioms source_equivalence\n")
    rc, log = lean_run(target, model, "Equiv.lean", module=True)
    result["expression_equivalence"] = proof_result(rc, log, ["source_equivalence"])
    if result["source_totality"]["status"] == result["expression_equivalence"]["status"] == "kernel":
        (target/"ComposeRow.lean").write_text(
            "import Safety\nimport Equiv\nopen Campaign6 Campaign6.Evaluation\n" + OPTIONS +
            f"theorem source_to_elf (r : RegFile) : runElf image {FUEL} r = runSource r src :=\n"
            f"  exported_source_to_elf src cert image {FUEL} machine_accept src_total source_equivalence r\n"
            "#print axioms source_to_elf\n")
        rc, log = lean_run(target, model, "ComposeRow.lean", module=True)
        result["composition"] = proof_result(rc, log, ["source_to_elf"])
    else:
        result["composition"] = {"status":"blocked", "reason":"source totality or return equivalence not foundational-axiom checked"}
    prove_property(row, target, model, result)
    return result


def prove_property(row, target, model, result):
    """ELF result equals the program's written contract, for all registers.

    The contract is diverse/specifications.py, exported by export_spec (trusted
    translation, compared with z3 on fixed vectors).
    """
    try:
        text, expected = export_spec.module(row["category"], row["id"])
    except Exception as err:
        result["contract_export"] = {"status": "rejected", "reason": reason(err)}
        return
    (target/"Spec.lean").write_text("import ScalarSource\n" + OPTIONS + text)
    rc, log = lean_run(target, model, "Spec.lean", module=True)
    found = re.search(r"^\[([0-9, \n]*)\]", log, re.M)
    if rc or not found or [int(n) for n in found[1].split(",")] != expected:
        result["contract_export"] = {"status": "rejected", "reason": "Lean and z3 disagree on a vector" if not rc else log[:380]}
        return
    result["contract_export"] = {"status": "passed", "vectors": len(expected), "lean_sha256": sha(text.encode())}
    head = "import Scalar\nimport Machine\nimport Spec\nimport EvalRules\n"
    direct = ("theorem meets (r : RegFile) : Campaign6.eval r cert = spec (r 10) (r 11) (r 12) := by\n"
              + PROPERTY_TACTIC.replace("[src]", "[cert]"))
    routes = [direct]
    if result["expression_equivalence"]["status"] == "kernel":
        routes.insert(0, "theorem source_meets (r : RegFile) : value r src = spec (r 10) (r 11) (r 12) := by\n"
            + PROPERTY_TACTIC + "theorem meets (r : RegFile) : Campaign6.eval r cert = spec (r 10) (r 11) (r 12) :=\n"
            "  (source_equivalence r).trans (source_meets r)\n")
    for number, route in enumerate(routes):
        name = "Property.lean" if number == 0 else "PropertyDirect.lean"
        imports = head + ("import Equiv\n" if "source_meets" in route else "")
        (target/name).write_text(imports + "open Campaign6 Campaign6.Evaluation\n" + OPTIONS + route +
            f"theorem elf_meets_contract (r : RegFile) :\n    runElf image {FUEL} r = some (spec (r 10) (r 11) (r 12)) := by\n"
            "  rw [machine_universal, meets]\n#print axioms elf_meets_contract\n")
        rc, log = lean_run(target, model, name, module=True)
        result["property"] = proof_result(rc, log, ["elf_meets_contract"])
        if result["property"]["status"] == "kernel":
            result["property"]["route"] = "source" if "source_meets" in route else "machine"
            break


def summary(rows):
    stages = ("parse","scalar_export","elf","qemu","source_totality","machine_certificate",
              "expression_equivalence","composition","contract_export","property")
    def group(values):
        return {stage: dict(sorted(__import__("collections").Counter(r[stage]["status"] for r in values).items())) for stage in stages} | {
            "count": len(values), "qemu_vectors": sum(r["qemu"].get("cases",0) for r in values)}
    return {"all": group(rows), "categories": {k: group([r for r in rows if r["category"]==k])
             for k in sorted({r["category"] for r in rows})}}


def implementation_paths():
    return MODEL_PATHS + [
        "contracts/campaign6-evaluation/evaluate.py", "contracts/campaign6-evaluation/roster.json",
        "contracts/campaign6-evaluation/freeze.py", "contracts/campaign8-coverage/export_spec.py",
        "diverse/specifications.py", "r2r/front.py", "r2r/semantics.py", "r2r/rust.py",
        "r2r/build.py", "pyproject.toml", "rust-toolchain",
    ]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--split", required=True, choices=["development","held-out"])
    p.add_argument("--implementation", help="exact git SHA of frozen evaluation implementation")
    p.add_argument("--workers", type=int, default=3)
    args = p.parse_args()
    if args.split == "held-out" and not args.implementation:
        p.error("held-out evaluation requires an exact frozen --implementation")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    roster = json.loads((HERE/"roster.json").read_text())
    validate(ROOT, roster)
    implementation = args.implementation or "development-unfrozen"
    hashes = {path: sha((ROOT/path).read_bytes()) for path in implementation_paths()}
    if args.implementation:
        if not re.fullmatch(r"[0-9a-f]{40}", implementation):
            p.error("implementation must be a full 40-hex commit SHA")
        for path,digest in hashes.items():
            pinned = subprocess.check_output(["git","show",f"{implementation}:{path}"],cwd=ROOT)
            if sha(pinned) != digest:
                raise ValueError(f"implementation drift: {path}")
    model = out/"model"
    model.mkdir()
    for relative in MODEL_PATHS:
        shutil.copyfile(ROOT/relative, model/Path(relative).name)
    audit = ""
    for module in MODEL_MODULES:
        rc, log = lean_run(model,model,module+".lean",module=True,timeout=120)
        if rc or "sorryAx" in log or "._native." in log or "Lean.ofReduceBool" in log:
            raise RuntimeError("Model proof failed:\n"+log)
        audit += log
    (model/"lean.audit").write_text(audit)
    rows = [r for r in roster["programs"] if r["split"]==args.split]
    expected = 80 if args.split=="development" else 20
    assert len(rows)==expected
    tools = {}
    for name, command_line in {
        "lean":[LEAN,"--version"], "rustc":["rustc","-vV"], "qemu":["qemu-riscv32","--version"],
    }.items():
        rc, log = command(command_line,ROOT)
        if rc: raise RuntimeError(name+log)
        tools[name] = log.strip()
    metadata = {"base":BASE,"implementation":implementation,"implementation_sha256":hashes,
                "split":args.split,"fuel":FUEL,"target":"rv32im","requested_qemu_cases":CASE_COUNT,
                "toolchains":tools, "roster_sha256":sha((HERE/"roster.json").read_bytes())}
    result = []
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        futures = {pool.submit(evaluate,(r,out/r["id"],model)):r for r in rows}
        for future in as_completed(futures):
            row = futures[future]
            try:
                item = future.result()
            except Exception as err:
                raise RuntimeError("unexpected infrastructure failure for "+row["id"]) from err
            result.append(item)
            print(row["id"], *(item[key]["status"] for key in ("source_totality","machine_certificate","expression_equivalence","composition","contract_export","property","qemu")),flush=True)
            dump({"metadata":metadata,"results":sorted(result,key=lambda r:(r["category"],r["id"])),
                  "summary":summary(result)},out/"report.json")
    assert len(result)==expected
    print(json.dumps(summary(result),sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
