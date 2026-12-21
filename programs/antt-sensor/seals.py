"""Check the same 22 dependencies with a second, separately pinned importer."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REVISION = "b3d48d69b8efd55717fbc6755add0d7f9353b27d"
OWNERS = {"std.Nat.mul-add", "std.Nat.add-mul"}


def replay(root, e, report, lean):
    from antt2lean.cli import dependency_order
    from antt2lean.seals import validate_table
    from bench.seal_closure import proofs
    closure = dependency_order(e, ["std.Nat.add-mul"])
    rows = report["full_path_replay"]
    if (len(closure) != 22 or set(closure) != {r["name"] for r in rows} or len(rows) != 22
            or any(e.items[n].admission != 1 or e.assumptions[n] for n in closure)
            or any(e.items[r["name"]].digests() != r["digests"] for r in rows)):
        raise ValueError("different exports, assumptions or dependencies")
    links = validate_table(e, closure)
    if (set(links) != OWNERS or {s.symbol for s in links.values()} !=
            {r["name"] for r in rows if r["status"] == "unsupported"}):
        raise ValueError("unexpected seal owner or failure")
    text, expected = proofs(e, links)
    (root / "Seals.lean").write_text("import Source\n" + text + "\n")
    proc = subprocess.run([lean, "-j1", "-s", "65536", "Seals.lean"], cwd=root,
                          env={**os.environ, "LEAN_PATH": str(root)}, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    (root / "Seals.audit").write_text(proc.stdout)
    names = re.findall(r"'([^']+)' does not depend on any axioms", proc.stdout)
    if (proc.returncode or sorted(names) != sorted(expected)
            or "depends on axioms:" in proc.stdout or "sorry" in proc.stdout):
        raise ValueError(proc.stdout)
    return dict(checker_revision=REVISION, export=e.digest, original_export=report["export_sha256"],
                original_lean_sha256=sha256((root / "Source.lean").read_bytes()).hexdigest(),
                original_declarations=20, strict_failures=report["strict_closure_failures"],
                owners={n: [x.symbol, x.unfolding] for n, x in links.items()}, audited=names)


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    checkout = Path(os.environ["SEAL_CHECKER"]).resolve()
    if subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip() != REVISION:
        raise ValueError("wrong seal checker revision")
    sys.path.insert(0, str(checkout))
    from antt2lean.source import module
    imports = (root / "Imports.antt").read_text()
    export = module(imports, Path(os.environ["RATTLE_DIR"]) / "antt", both=True, extensions=())
    result = replay(root, export, json.loads((root / "report.json").read_text()), os.environ["LEAN"])
    (root / "seals.json").write_text(json.dumps(result, indent=2) + "\n")
    print("Checked both seal equations against all 22 source dependency identities")
