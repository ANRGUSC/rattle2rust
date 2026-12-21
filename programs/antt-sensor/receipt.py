"""Independently join a C3 run to the source tree, replay inputs and audits."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE.parent / "antt-c3-example"
sys.path[:0] = [str(HERE.parents[1]), str(EXAMPLE), str(HERE.parent / "antt-c3-board")]
from evidence import baseline, decode_json
from firmware import READINGS, window
from image_layout import linked_layout
from sensor_contracts import SOURCE, lower
from r2r.rust import rust


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def detached(run):
    """Give Lean a valid alternative derivation that bypasses the contract lemma."""
    marker = "  have w := (weighted_iff s.left s.right s.ticks amount).mpr rfl"
    source = (HERE / "Sensor.lean").read_text()
    require(source.count(marker) == 1, "negative control no longer applicable")
    changed = source.replace(marker, """  have w : amount.toNat = weightedSpec s.left.toNat s.right.toNat s.ticks.toNat := by
    simp only [amount, weighted, weightedSpec, BitVec.toNat_mul, BitVec.toNat_add]""")
    with TemporaryDirectory() as tmp:
        Path(tmp, "Detached.lean").write_text(changed)
        p = subprocess.run([os.environ.get("LEAN", "lean"), "-j1", "-s", "65536", "Detached.lean"],
                           cwd=tmp, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           env={**os.environ, "LEAN_PATH": str(run)}, timeout=600)
    (run / "Detached.audit").write_text(p.stdout)
    reason = "missing dependency Weighted.Loop.update_eq -> Weighted.Loop.weighted_iff"
    require(p.returncode and reason in p.stdout and p.stdout.count("error:") == 1 and
            "'Weighted.Loop.source_boot' depends on axioms:" in p.stdout, p.stdout)
    return reason


def reconstruct(run):
    ref = baseline(run)
    report, loop, seals = [decode_json((run / p).read_bytes())
                            for p in ("report.json", "loop.json", "seals.json")]
    require(digest(run / "Source.lean") == seals["original_lean_sha256"] ==
            "82d3bb48320725fa9306cffbbc6b63b10e8fa1fce83c682bb3dcff90d17c3c00",
            "different AnTT translation")
    require(seals["original_export"] == report["export_sha256"] and
            set(seals["owners"]) == {"std.Nat.mul-add", "std.Nat.add-mul"} and
            seals["strict_failures"] == report["strict_closure_failures"] and
            len(seals["audited"]) == 4, "wrong arithmetic evidence")
    require(loop["swapped_elf_rejected"] and loop["swapped_regions_rejected"], "missing swap controls")
    bodies, predicates = lower(SOURCE.read_text(), (EXAMPLE / "kernel.rt").read_text())
    layouts = []
    for root, fw, certificate in [(run, report["firmware"], loop),
                                   (run / "relocated", report["firmware"]["relocated"], loop["relocated"])]:
        layout, image = linked_layout((root / "firmware.elf").read_bytes(), READINGS, window)
        require(fw["contract_sha256"] == digest(SOURCE) and
                fw["rust_sha256"] == digest(root / "kernel.rs") and
                (root / "kernel.rs").read_text() == rust(bodies) and
                (root / "Predicates.lean").read_text() == predicates, "stale contract or translation")
        require(fw["elf_sha256"] == certificate["elf_sha256"] == digest(root / "firmware.elf") and
                fw["image_sha256"] == certificate["image_sha256"] == sha256(image).hexdigest() and
                fw["layout"] == certificate["layout"] == layout.document(), "wrong image")
        for name in ("Sensor", "Loaded", "Boot", "Loop", "Linked", "Stream", "Machine"):
            source = (HERE if name == "Sensor" else EXAMPLE) / (name + ".lean")
            require(digest(source) == digest(root / source.name), "detached " + name)
        log = (root / "Sensor.audit").read_text()
        require("Verified sensor contract dependencies" in log, "missing proof dependencies")
        goals = ["Weighted.Loop." + n for n in ("source_boot", "source_loop", "split_input",
                 "empty_input", "exact_input", "advance_iff", "weighted_iff")]
        for goal in goals:
            require("'" + goal + "'" in log and
                    set(certificate["audits"][goal]) <= {"propext", "Classical.choice", "Quot.sound"},
                    "missing or unsafe theorem " + goal)
        layouts.append(dict(elf=fw["elf_sha256"], loaded=fw["image_sha256"], layout=fw["layout"],
                            transitions=fw["steps"]["transitions"], mutant=fw["mutation_steps"]["transitions"],
                            proofs=certificate["audits"], audit_sha256=digest(root / "Sensor.audit")))
    require(layouts[0]["loaded"] != layouts[1]["loaded"], "duplicate image")
    return dict(schema=1, source=dict(rattle=digest(SOURCE), kernel=digest(EXAMPLE / "kernel.rt"),
                obligations=digest(HERE / "obligations.json"), proof_input=digest(HERE / "proofs/Lib.antt"), predicates=digest(run / "Predicates.lean"),
                rust=digest(run / "kernel.rs"), lean=digest(HERE / "Sensor.lean")),
                inputs=ref.identities, antt_revision=report["antt_revision"],
                translator=report["antt2lean_revision"], lean=report["lean"], rustc=report["firmware"]["rustc"],
                declarations=report["full_path_replay"], seal_metadata=seals, layouts=layouts,
                scope=dict(original_arithmetic=True, replacement_proofs=False, original_sensor_producer="separate",
                           symbolic="two typed u32 postconditions", emulator=True, physical=False,
                           assumptions=["set interpretations listed per dependency", "valid buffer and loop registers",
                                        "RAM, interrupt-free execution and MMIO store log through first WFI"]))


if __name__ == "__main__":
    run = Path(sys.argv[1]).resolve()
    data = reconstruct(run)
    data["detachment_rejected"] = detached(run)
    path = run / "receipt.json"
    if path.exists():
        require(decode_json(path.read_bytes()) == data, "receipt changed")
    else:
        path.write_text(json.dumps(data, indent=2) + "\n")
    print("Reconstructed both sensor certificates and rejected a detached proof")
