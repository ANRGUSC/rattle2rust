"""Rebuild the application theorem on both ELF placements without trusting supplied oleans."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from archive import verify_archive
import elf_input
from offline import replay
from receipt import HERE, digest, require
import test_elf_input
import step_proof

GOALS = {
    "SourceSemantics": ("Rattle", """roundtrip parsed eval_asFormula contract_iff checked
        weighted_post advance_post weighted_correct advance_correct weighted_eq advance_eq
        step_eq run_eq source_agreement rattle_loop rattle_boot"""),
    "ElfImage": ("", "elf_loaded elf_boot"),
    "Application": ("Application", """checked_source simulation checked_bytes prefix_line
        refines live boot source_to_firmware"""),
    "StepProof": ("Steps", "path boot"),
    "Endpoint": ("Application", "certified"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def compile_module(folder, name, reject=False):
    command = [os.environ.get("LEAN", "lean"), "-j1", "-s", "65536"]
    if not reject:
        command.extend(["-o", name + ".olean"])
    p = subprocess.run([*command, "./" + name + ".lean"], cwd=folder, timeout=240,
                       env={**os.environ, "LEAN_PATH": str(folder)},
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if reject:
        require(p.returncode == 1 and "rfl" in p.stdout and "error:" in p.stdout
                and "sorryAx" in p.stdout, "unexpected mutation result: " + p.stdout[:1200])
        return
    require(p.returncode == 0, p.stdout[:3000])
    if name == "ElfBytes":
        return {}
    namespace, goals = GOALS[name]
    expected = {"Weighted.Loop." + (namespace + "." if namespace else "") + g
                for g in goals.split()}
    reports = {}
    for n, deps in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", p.stdout):
        audited = {x.strip() for x in deps.split(",") if x.strip()}
        require(n not in reports and audited <= ALLOWED, "unexpected dependency for " + n)
        reports[n] = sorted(audited)
    require(set(reports) == expected, "missing or extra reports: " + repr(expected ^ reports.keys()))
    if name == "ElfImage":
        require(not reports["Weighted.Loop.elf_loaded"], "ELF computation acquired axioms")
    return reports


def reject_source(folder):
    for file, module, before, after in (
        ("src/lib.rt", "SourceSemantics", b"wrapping_mul", b"wrapping_add"),
        ("src/lib.rt", "SourceSemantics", b" * count", b" + count"),
        ("application/stream.rt", "Application", b"sample.right", b"sample.left"),
        ("application/stream.rt", "Application", b"advance(total, amount)", b"advance(total, total)"),
    ):
        path = folder / file
        original = path.read_bytes()
        require(original.count(before) == 1, "obsolete mutation")
        try:
            path.write_bytes(original.replace(before, after))
            compile_module(folder, module, reject=True)
        finally:
            path.write_bytes(original)
        print("Rejected", before.decode(), "->", after.decode())


def certify_layout(folder):
    for name in ("src/lib.rt", "application/stream.rt"):
        dst = folder / name
        dst.parent.mkdir(exist_ok=True)
        shutil.copyfile(HERE / name, dst)
    elf = folder / "firmware.elf"
    (folder / "ElfBytes.lean").write_text(elf_input.render(elf))
    compile_module(folder, "ElfBytes")
    reports = {}
    for module in GOALS:
        dst = folder / (module + ".lean")
        if module == "StepProof":
            dst.write_text(step_proof.render(folder))
        else:
            shutil.copyfile(HERE / dst.name, dst)
        reports.update(compile_module(folder, module))
    require(not reports["Weighted.Loop.Steps.path"], "expected axiom-free instruction proof")
    step_proof.reject(folder)
    test_elf_input.check(folder)
    return dict(elf_sha256=digest(elf), audits=reports, rejected_elf_changes=4,
                rejected_register_changes=1, instructions=815)


def certify(args):
    layouts = []

    def inspect(root):
        for folder in (root, root / "relocated"):
            layouts.append(certify_layout(folder))
        reject_source(root)

    if args.archive:
        evidence = verify_archive(args.archive.resolve(), inspect)
    else:
        replay(args.run.resolve(), inspect)
        evidence = None
    require(len(layouts) == 2 and layouts[0]["elf_sha256"] != layouts[1]["elf_sha256"]
            and layouts[0]["audits"] == layouts[1]["audits"], "inconsistent relocation")
    raw = (HERE / "src/lib.rt").read_bytes() + (HERE / "application/stream.rt").read_bytes()
    return dict(schema="rattle2rust.integrator/2", source_sha256=sha256(raw).hexdigest(),
                theorem="Weighted.Loop.Application.certified", layouts=layouts,
                rejected_source_changes=4, scalar_producer_archive=evidence,
                scope="Static RV32IMC ELF, modeled loop and 815 instructions through arrival at first WFI. No physical execution.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--archive", type=Path)
    group.add_argument("--run", type=Path)
    opts = parser.parse_args()
    with redirect_stdout(sys.stderr):
        result = certify(opts)
    print(json.dumps(result, indent=2))
