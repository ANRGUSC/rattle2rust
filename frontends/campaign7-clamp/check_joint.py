"""Join freshly generated compiler-header and exact linked MIR/ELF artifacts.

Recheck cross-repository artifact identity, compile the actual generated
HeaderContracts module, and kernel-check the general composed theorem at
that exact application. A header-only hash mutation must fail the Lean
binding theorem even though the header's predicate proofs still compile.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
EXPECTED = json.loads((HERE / "provenance.json").read_text())
RECORD = json.loads((HERE / "identity.json").read_text())


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def correlate(machine, header, m, h):
    for key, alt in (("source_sha256", "source_sha256"),
                     ("artifact_sha256", "expected_mir_sha256"),
                     ("function_id", "expected_mir_function_id")):
        require(m[key] == h[alt] == EXPECTED[key], f"cross-repository {key} mismatch")
    require(h["function"] == EXPECTED["function"], "wrong header function")
    require(m["live_compiler_byte_identical"] and
            m["lean_direct_mir_to_machine"] == "kernel-checked", "not live MIR proof")
    require(h["header"]["kernels"] == ["new", "proved"] and
            h["header"]["axioms"] == [] and len(h["header"]["proofs"]) == 6,
            "incomplete original contract proof")
    require(h["rattle"] == EXPECTED["upstream_pin"], "upstream revision mismatch")
    require(digest(machine / "live/source.rt") == digest(header / "source.rt") == EXPECTED["source_sha256"],
            "contract source snapshot differs from machine source snapshot")
    require(digest(machine / "live/crate.rtb") == EXPECTED["artifact_sha256"], "stale live MIR")
    require(digest(machine / "clamp.elf") == m["elf_sha256"], "stale machine image")
    require(digest(header / "HeaderContracts.lean") == h["header_module_sha256"], "stale generated header")
    require(digest(header / "host/kernel-audit.log") == h["kernel_audit_sha256"], "stale AnTT kernel audit")


def identity(machine, header, m, h, lean):
    """The record's entries for the artifacts this run used.

    Files are hashed here. The AnTT content hashes and the scalar export's
    hash come from the header replay's report, which computed them.
    """
    version = subprocess.check_output([lean, "--version"], text=True)
    return {
        "function": h["function"],
        "function_id": h["expected_mir_function_id"],
        "source_sha256": digest(machine / "live/source.rt"),
        "contract": {
            "selected_header_sha256": digest(header / "SelectedHeader.rt"),
            "content_hashes": h["header"]["content_hashes"],
            "scalar_export_sha256": h["export_sha256"],
            "lean_module_sha256": digest(header / "HeaderContracts.lean"),
        },
        "mir_sha256": digest(machine / "live/crate.rtb"),
        "rust_sha256": digest(machine / "clamp.rs"),
        "elf_sha256": digest(machine / "clamp.elf"),
        "theorem": "Campaign7.Clamp.Joint.source_bound_end_to_end",
        "toolchain": {
            "rattle": h["rattle"],
            "rustc": m["rustc"].split()[1],
            "lean": version.split("version ")[1].split(",")[0],
        },
    }


def check_identity(actual):
    require(set(RECORD) - {"record"} == set(actual), "identity record has unchecked entries")
    for key, value in actual.items():
        require(RECORD[key] == value, f"identity record differs at {key}: {value}")


def lean_run(lean, cwd, src, paths, *, module=False, strict=True, negative=None):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    args = [lean]
    if strict:
        args.append("-DwarningAsError=true")
    if module:
        args.extend(["-o", src.stem + ".olean"])
    args.append(src.name)
    result = subprocess.run(args, cwd=cwd, env=env, text=True, timeout=300,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (cwd / f"{src.stem}.audit").write_text(result.stdout)
    if negative:
        require(result.returncode != 0 and negative in result.stdout,
                f"expected joint mutation rejection: {result.stdout[-1500:]}")
        print("kernel rejected changed header binding", flush=True)
    else:
        require(result.returncode == 0 and "sorryAx" not in result.stdout,
                f"Lean check failed: {result.stdout[-1800:]}")
        print(f"kernel accepted {src.name}", flush=True)
    return result.stdout


def check(machine, header, lean):
    m = json.loads((machine / "report.json").read_text())
    h = json.loads((header / "report.json").read_text())
    correlate(machine, header, m, h)
    # Check the negative correlation independently of Lean.
    changed = dict(h, expected_mir_function_id="0000000000000000")
    try:
        correlate(machine, header, m, changed)
    except ValueError as exc:
        require(str(exc) == "cross-repository function_id mismatch", "unexpected mismatch")
    else:
        raise ValueError("wrong header function identity accepted")
    same = identity(machine, header, m, h, lean)
    check_identity(same)
    try:
        check_identity(dict(same, elf_sha256=m["mutant_elf_sha256"]))
    except ValueError as exc:
        require("elf_sha256" in str(exc), "unexpected identity mismatch")
    else:
        raise ValueError("another ELF accepted under the same identity record")
    # Recompile the actual fresh translated header source into this proof
    # directory; avoid relying on an externally provided .olean.
    generated = machine / "HeaderContracts.lean"
    shutil.copyfile(header / generated.name, generated)
    lean_run(lean, machine, generated, [machine], module=True, strict=False)
    # Rebuild the machine proof from the checked ELF, not from a stored .olean.
    linked = machine / "LinkedClamp.lean"
    require(linked.read_bytes() == (HERE / linked.name).read_bytes(), "stale machine proof source")
    lean_run(lean, machine, linked, [machine], module=True)
    proof = machine / "JointClamp.lean"
    shutil.copyfile(HERE / proof.name, proof)
    accepted = lean_run(lean, machine, proof, [machine], module=True)
    standard = " depends on axioms: [propext, Classical.choice, Quot.sound]"
    for name in ("same_artifacts", "corresponds"):
        require(f"'Campaign7.Clamp.Joint.{name}' does not depend on any axioms" in accepted,
                f"missing axiom-free audit {name}")
    for name in ("mir_satisfies", "end_to_end", "source_bound_end_to_end",
                 "every_return", "exact_exported_result"):
        require(f"'Campaign7.Clamp.Joint.{name}'" + standard in accepted,
                f"missing standard-axiom audit {name}")

    # Change only the body digest metadata of the freshly generated Header
    # module. Its mathematical predicate remains identical, so it must
    # compile; the binding theorem must nevertheless fail on joint import.
    bad = machine / "mutant-header"
    bad.mkdir()
    old = 'def bodiesDigest : String := "' + EXPECTED["artifact_sha256"] + '"'
    new = 'def bodiesDigest : String := "' + "0" * 64 + '"'
    original = generated.read_text()
    require(original.count(old) == 1, "header metadata mutation absent")
    bad_header = bad / generated.name
    bad_header.write_text(original.replace(old, new))
    lean_run(lean, bad, bad_header, [bad, machine], module=True, strict=False)
    bad_proof = bad / proof.name
    shutil.copyfile(proof, bad_proof)
    lean_run(lean, bad, bad_proof, [bad, machine], negative="is false")

    require(f"'{RECORD['theorem']}'" in accepted, "record names an unchecked theorem")
    require(digest(machine / "clamp.elf") == RECORD["elf_sha256"], "ELF changed during the check")
    joint = {
        "identity_record_sha256": digest(HERE / "identity.json"),
        "identity_record_matches": True,
        "source_sha256": m["source_sha256"],
        "artifact_sha256": m["artifact_sha256"],
        "function_id": m["function_id"],
        "elf_sha256": m["elf_sha256"],
        "header_module_sha256": h["header_module_sha256"],
        "kernel_header_audit_sha256": h["kernel_audit_sha256"],
        "qemu_precondition_cases": m["qemu_precondition_cases"],
        "joint_theorem": "Campaign7.Clamp.Joint.source_bound_end_to_end",
        "all_returns_theorem": "Campaign7.Clamp.Joint.every_return",
        "exact_result_theorem": "Campaign7.Clamp.Joint.exact_exported_result",
        "joint_lean_audit_sha256": digest(machine / "JointClamp.audit"),
        "header_identity_negative": True,
        "semantic_machine_negative": True,
        "original_contract_proofs": h["header"]["proofs"],
        "source_compiler_correctness_proved": False,
        "full_rattle_or_hardware_certification": False,
    }
    (machine / "joint-report.json").write_text(json.dumps(joint, indent=2) + "\n")
    print(json.dumps(joint, indent=2), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--machine", type=Path, required=True)
    p.add_argument("--header", type=Path, required=True)
    p.add_argument("--lean", default=os.getenv("LEAN", "lean"))
    a = p.parse_args()
    check(a.machine.resolve(), a.header.resolve(), a.lean)


if __name__ == "__main__":
    main()
