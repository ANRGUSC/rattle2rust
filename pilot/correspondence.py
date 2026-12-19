"""Build AnTT correspondence proofs against the compiler's elaborated scalar bindings."""

from pathlib import Path
import json
import re
import shutil
import tempfile
import subprocess
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from frontends.rattle import compiler

EVIDENCE = ROOT / "evidence/contracts"


def compile_bridge(work):
    """Extend the project with a client of Results and the translated archive."""
    source = compiler.driver()
    anchor = '    p.export(&path("Results"));'
    if source.count(anchor) != 1:
        raise ValueError("Missing host project export")
    source = source.replace(
        anchor,
        anchor + """
    p.accept_axiom("Prim.Axiom.lem");
    let mut bridge = Files::default();
    bridge.add("Lib.antt", &fs::read_to_string("Bridge.antt").unwrap(), NO_LOCATION);
    p.add_files(&path("Correspondence"), bridge);
    p.export(&path("Correspondence"));
""",
    )
    with patch.object(compiler, "driver", return_value=source):
        compiler.compile_host(work)


def arguments(kinds, relation):
    env = list(zip(["x", "y"], kinds))
    if relation:
        env.insert(0, ("v", relation))
    return env


def environment(env, kind, translated):
    base = "0" if kind == "nat" else "false"
    op = "P.cond (Nat-beq" if translated else "cond (eqb"
    for name, ty in reversed(env):
        if ty == kind:
            index = {"v": 0, "x": 1, "y": 2}[name]
            val = name if ty == "nat" else f"(eqb {name} 1)"
            base = f"{op} i {index}) {val} ({base})"
    return f"(λ i. {base})"


def generate(name, inputs, result):
    if not 1 <= len(inputs) <= 2:
        raise ValueError("Expected a unary or binary contract")
    args = ["x", "y"][: len(inputs)]
    packed = "nil"
    for arg in reversed(args):
        packed = f"(pair (scalar {arg}) {packed})"
    for side in ("domain", "relation"):
        post = side == "relation"
        stem = name + "_" + side
        env = arguments(inputs, result if post else None)
        params = " ".join(args + (["v"] if post else []))
        lean = " ".join(a if k == "nat" else f"(eqb {a} 1)" for a, k in env)
        lhs = f"(C.{name}_stated ctx regions)." + (
            f"Ensures call {packed} (scalar v)" if post else f"Requires call {packed}"
        )
        ns, bs, tns, tbs = [
            environment(env, k, translated)
            for translated in (False, True)
            for k in ("nat", "bool")
        ]
        yield f"""
pub {stem}_ast : encode C.{stem}_tree ≡ T.{stem}_tree
{stem}_ast = refl

pub {stem}_corr : (ctx : Context) (regions : Regions) (call : ThisCall) ({params} : ℕ) →
    {lhs} ↔ T.{stem.capitalize()} {lean}
{stem}_corr ctx regions call {params} =
  let a = C.{stem}_packed ctx regions call {params} in
  let b = T.{stem}_reflects {lean} in
  let t = T.reflects {tns} {tbs} T.{stem}_tree in
  let ns : ℕ → ℕ = {ns} in
  let bs : ℕ → Bool = {bs} in
  let e = formulas ns bs C.{stem}_tree ∙ C.native_complete ns bs C.{stem}_tree in
  (λ z. b.1 (t.0 (e ∙ a.0 z)), λ z. a.1 (sym e ∙ t.1 (b.0 z)))
"""


def prepare(work, archive, arch):
    table = (EVIDENCE / "headers.tsv").read_text()
    (work / "headers.tsv").write_text(table)
    (work / "Elaborated.antt").write_bytes((EVIDENCE / "Elaborated.antt").read_bytes())
    (work / "folders.tsv").write_text(compiler.folders() + f"ml\t{archive}/tree/src\n")
    proof = (HERE / "Evaluator.antt").read_text().replace("ml.ARCH", "ml." + arch)
    for line in table.splitlines():
        name, _, _, types, result, _, _ = line.split("\t")
        proof += "".join(generate(name, types.split(","), result))
    (work / "Bridge.antt").write_text(proof)


def verify_sources():
    from frontends.rattle import projections
    from frontends.rattle.suite import suite

    items = suite()
    if len(items) != 14 or len({b.name for b, _ in items}) != 14:
        raise ValueError("Expected the original 14 distinct contracts")
    for file, generated in (
        ("headers.tsv", compiler.rows(items)),
        ("Elaborated.antt", projections.elaborate(items)),
    ):
        if (EVIDENCE / file).read_text() != generated:
            raise ValueError(
                f"Archived {file} differs from the pinned Rattle source projection"
            )
    return [f"{b.name}_{side}" for b, _ in items for side in ("domain", "relation")]


def verify_archive(archive, arch, stems):
    lean = " ".join((archive / "lean.log").read_text().split())
    report = (archive / "translation.log").read_text()
    for stem in stems:
        name = stem.rsplit("_", 1)[0]
        namespace = f"Archive_Cert_{name}_{arch}.Cert_{name}_{arch}"
        target = f"{namespace}.{stem}_reflects"
        if f"'{target}' depends on axioms: [propext, Quot.sound]" not in lean:
            raise ValueError(f"Unexpected Lean axiom report for {target}")
        pattern = (
            rf'^-- {re.escape(target)}\n"ml\.{arch}\.{stem}_reflects" : .*\n'
            r'-- it rests on .*axioms: "Prim.Axiom.lem"$'
        )
        if not re.search(pattern, report, re.M):
            raise ValueError(f"Missing result or unexpected AnTT axioms for {target}")
    if "PASSED: 254 of 254 declarations" not in report:
        raise ValueError("Incomplete translation of archived declarations")
    print(arch, report.splitlines()[-1], flush=True)


def audit_kernel(log, names):
    if not all(
        part in log.splitlines() for part in ("kernel: new", "kernel: proved", "passed")
    ):
        raise ValueError("Missing kernel result")
    result = {}
    for name in names:
        axiom = "none" if name.endswith("_ast") else '"Prim.Axiom.lem"'
        pattern = (
            rf'^-- content hash of the statement of "Correspondence\.{name}": ([0-9a-f]{{64}}); 0 level parameters\n'
            rf"-- it rests on .*axioms: {re.escape(axiom)}$"
        )
        match = re.search(pattern, log, re.M)
        if not match:
            raise ValueError(f"Missing statement or changed axioms for {name}")
        result[name] = match[1]
    return result


def negative_controls(driver, work):
    """Try the wrong tree and swapped argument order in a disposable copy."""
    negatives = [
        (
            "tree",
            "encode C.checks_domain_tree ≡ T.checks_domain_tree",
            "encode C.checks_domain_tree ≡ T.has_flag_domain_tree",
            ("T.has_flag_domain_tree", "expected type", "but this has type"),
        ),
        (
            "order",
            "C.is_at_most_relation_packed ctx regions call x y v",
            "C.is_at_most_relation_packed ctx regions call y x v",
            (
                "(C.is_at_most_stated ctx regions).Ensures",
                "pair (scalar x)",
                "pair (scalar y)",
            ),
        ),
    ]
    source = (work / "Bridge.antt").read_text()
    with tempfile.TemporaryDirectory(dir=work.parent) as tmp:
        bad = Path(tmp) / "negative"
        shutil.copytree(work, bad)
        for key, old, new, markers in negatives:
            if source.count(old) != 1:
                raise ValueError(f"Missing unique mutation target {key}")
            (bad / "Bridge.antt").write_text(source.replace(old, new))
            result = subprocess.run(
                [driver, "cache"], cwd=bad, text=True, capture_output=True
            )
            (work / f"rejected-{key}.log").write_text(result.stderr)
            if result.returncode != 1 or any(m not in result.stderr for m in markers):
                raise ValueError(
                    f"Missing expected rejection for {key}: {result.stderr[:300]}"
                )


def replay(archive, arch, driver, stems):
    verify_archive(archive, arch, stems)
    work = archive / "correspondence"
    work.mkdir()
    prepare(work, archive, arch)
    subprocess.run([driver, "cache"], cwd=work, check=True)
    names = ["remainder", "numbers", "flags", "formulas", "semantics"]
    names.extend(f"{stem}_{suffix}" for stem in stems for suffix in ("ast", "corr"))
    command = [
        compiler.REPO / "antt/target/release/antt-core",
        "--kernel",
        "both",
        "--allow-native-ext",
        "nat,char,string",
        "--allow-axioms",
        "Prim.Axiom.lem,Prim.Axiom.ac,ml.Base.Choice.eps",
        "--step-limit",
        "500000000",
        "--hashes",
        *(part for name in names for part in ("--show", f"Correspondence.{name}")),
        "cache",
    ]
    with (work / "kernel.log").open("w") as report:
        subprocess.run(
            command, cwd=work, stdout=report, stderr=subprocess.STDOUT, check=True
        )
    hashes = audit_kernel((work / "kernel.log").read_text(), names)
    (work / "statements.json").write_text(json.dumps(hashes, indent=2) + "\n")
    if hashes != json.loads((HERE / "statements.json").read_text())[arch]:
        raise ValueError(f"Correspondence statement changed for {arch}")
    negative_controls(driver, work)
    print(
        f"{arch}: both kernels verified five evaluator lemmas, 28 tree equalities "
        "and 28 elaborated contract equivalences",
        flush=True,
    )


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    goals = verify_sources()
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        host = Path(tmp)
        compile_bridge(host)
        for target in ("rv32im", "rv32imc"):
            replay(root / target, target, host / "driver", goals)
