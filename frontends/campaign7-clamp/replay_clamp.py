"""Live, byte-locked Rattle bodies -> MIR-derived Rust -> exact RV32 ELF proof.

The emitted Rust is derived from decoded compiler MIR, not an independently
written or annotation-stripped source program. Lean verifies the actual linked
ELF against the emitted structured MIR semantics for every input. QEMU samples
are separate evidence, including a semantic instruction mutation.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
C6 = HERE.parent / "campaign6-mir"
sys.path.insert(0, str(C6))
sys.path.insert(0, str(ROOT))

from build_interfaces import COMPILER_SHA, LIBS, build_interfaces
from extract import Adapter, Rejected, bind, digest, lean_module, require
from replay import rejected, run_lean, verify_bytes, verify_decoder
from rattlec.analyze import build
from rattlec.mir_codec import MirError, decode

from emit_rust import rust_from_mir
from elftools.elf.elffile import ELFFile
from r2r.build import compile_rs, link, qemu

EXPECTED = json.loads((HERE / "provenance.json").read_text())
CLAUSES = {
    "requires": "0 < limit",
    "ensures": "(result ≤ limit) × (((result ≡ x) ↔ (x ≤ limit)) × ((result ≡ limit) ↔ (limit ≤ x)))",
}

LAW = r"""
namespace Campaign6.Mir.FixtureClamp
open Campaign6.Mir

theorem exact (x limit : BitVec 32) :
    body.run (inputs [x, limit]) = some (if x.toNat < limit.toNat then x else limit) := by
  simp [body, Code.run, Expr.eval, inputs, update, compareWord]
  split <;> simp_all

example : body.run (inputs [80, 100]) = some 80 := by decide
example : body.run (inputs [150, 100]) = some 100 := by decide
example : body.run (inputs [0xffffffff, 0xffffffff]) = some 0xffffffff := by decide

#print axioms exact
end Campaign6.Mir.FixtureClamp
"""

def bind_live(out, root):
    verify_decoder()
    binary = build_interfaces(root)
    source = HERE / "clamp.rt"
    archive = bytes.fromhex((HERE / "clamp.rtb.hex").read_text())
    verify_bytes(source.read_bytes(), archive, EXPECTED)
    live = out / "live"
    build(source, live, root, binary)
    snapshot = live / "source.rt"
    artifact = live / "crate.rtb"
    verify_bytes(snapshot.read_bytes(), artifact.read_bytes(), EXPECTED)
    require(artifact.read_bytes() == archive, "live upstream MIR differs from archived bytes")
    print("live byte-identical clamp bodies:", digest(artifact.read_bytes()), flush=True)
    manifest, code = bind(snapshot, artifact, EXPECTED["function"])
    for key in ("source_sha256", "artifact_sha256", "function_id", "width", "parameters",
                "lean_code_sha256", "lean_structured_sha256"):
        require(manifest[key] == EXPECTED[key], f"fixture {key} mismatch")
    contract_map = json.loads((live / "contracts.json").read_text())
    require(contract_map["source_sha256"] == EXPECTED["source_sha256"] and
            contract_map["artifact_sha256"] == EXPECTED["artifact_sha256"],
            "stale source annotation snapshot")
    site, = [site for site in contract_map["sites"] if site["name"] == "clamp"]
    require({c["kind"]: c["text"] for c in site["clauses"]} == CLAUSES and
            len(site["clauses"]) == 2, "unexpected source-level annotation text")
    # Source annotation scanner is diagnostic; this is not a proof that the
    # compiler's elaborated AnTT clauses have exactly these semantics.
    (out / "mir.manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    fn, = [fn for fn in decode(artifact.read_bytes())["functions"]
           if fn["id"] == EXPECTED["function_id"] and fn["name"] == EXPECTED["function"]]

    rejected(lambda: verify_bytes(snapshot.read_bytes().replace(b"0 < limit", b"0 = limit"), archive, EXPECTED),
             Rejected, "modified precondition")
    rejected(lambda: verify_bytes(snapshot.read_bytes() + b" ", archive, EXPECTED),
             Rejected, "modified source")
    damaged = bytearray(artifact.read_bytes())
    damaged[-1] ^= 1
    rejected(lambda: decode(bytes(damaged)), MirError, "altered upstream checksum")
    rejected(lambda: bind(snapshot, artifact, "rattle_preview::main"),
             Rejected, "unsupported application smoke-test call")
    bad = copy.deepcopy(fn)
    bad["body"][0]["args"][0] = len(fn["parameters"] + fn["variables"])
    rejected(lambda: Adapter(bad).generate(bad), Rejected, "out-of-range MIR destination")
    return manifest, code, fn


def check_models(out, lean, manifest, code):
    for source in (C6 / "Mir.lean", C6 / "Structured.lean",
                   ROOT / "contracts/campaign5/Composition.lean",
                   ROOT / "contracts/campaign6/Symbolic.lean",
                   ROOT / "contracts/campaign6-integration/Bridge.lean"):
        target = out / source.name
        shutil.copyfile(source, target)
        run_lean(lean, out, target, module=True)
    module = out / "Clamp.lean"
    rendered = lean_module(manifest, code, suffix="Clamp") + LAW
    module.write_text(rendered)
    run_lean(lean, out, module, module=True)
    altered = out / "ClampNegative.lean"
    require("(.cmp .lt " in rendered, "MIR comparator absent")
    changed = rendered.replace("(.cmp .lt ", "(.cmp .ge ")
    changed = "\n".join(line for line in changed.splitlines() if not line.startswith("example :"))
    altered.write_text(changed + "\n")
    run_lean(lean, out, altered, expect_failure="unsolved goals")


def link_mir(out, fn):
    rust = out / "clamp.rs"
    rust.write_text(rust_from_mir(fn, "clamp"))
    obj, elf = out / "clamp-rust.o", out / "clamp.elf"
    compile_rs(rust, obj, "rv32im")
    link(obj, elf, "clamp", "rv32im")
    return rust, elf


def positive_cases():
    edges = (0, 1, 2, 79, 80, 99, 100, 101, 255, 65535, 2**31-1, 2**31, 2**32-1)
    rows = {(x, limit) for x in edges for limit in edges if limit > 0}
    rng = random.Random(719)
    rows.update((rng.randrange(2**32), rng.randrange(1, 2**32)) for _ in range(128))
    return [(row, min(row)) for row in sorted(rows)]


def machine_mutation(out, elf):
    # BLTU (unsigned less-than branch) -> BGEU (unsigned greater/equal).
    # Both instructions decode in the verified leaf model: a malformed ELF
    # rejection alone is not counted as a semantic negative.
    with elf.open("rb") as f:
        text = ELFFile(f).get_section_by_name(".text")
        offset, data = text["sh_offset"], text.data()
    branches = [i for i in range(0, len(data), 4)
                if int.from_bytes(data[i:i+4], "little") & 0x707f == 0x6063]
    require(len(branches) == 1, "expected one unsigned comparator branch")
    pos = offset + branches[0]
    mutant = bytearray(elf.read_bytes())
    original = int.from_bytes(mutant[pos:pos+4], "little")
    mutant[pos:pos+4] = ((original & ~0x7000) | 0x7000).to_bytes(4, "little")
    path = out / "mutant" / "clamp.elf"
    path.parent.mkdir()
    path.write_bytes(mutant)
    return path


def check_machine(out, lean, elf):
    cases = positive_cases()
    count = qemu(elf, cases, "rv32im")
    require(count == len(cases), "incomplete QEMU precondition-domain evidence")
    boundary = qemu(elf, [((0, 0), 0), ((1, 0), 0), ((2**32-1, 0), 0)], "rv32im")
    require(boundary == 3, "incomplete QEMU outside-contract evidence")
    # The positive and zero-limit harnesses reuse the temporary filenames;
    # retain the larger one so the exact QEMU evidence is replayable too.
    count = qemu(elf, cases, "rv32im")

    target = out / "LinkedClamp.lean"
    shutil.copyfile(HERE / target.name, target)
    run_lean(lean, out, target, module=True)

    mutant = machine_mutation(out, elf)
    bad_lean = mutant.parent / target.name
    shutil.copyfile(HERE / target.name, bad_lean)
    run_lean(lean, out, bad_lean, expect_failure="is false")
    rejected(lambda: qemu(mutant, [((1, 2), 1)], "rv32im"),
             ValueError, "QEMU valid-encoding comparator mutation")
    print(f"QEMU: {count} precondition-domain cases, {boundary} boundary cases; mutation rejected", flush=True)
    return count, boundary, mutant


def replay(out, lean, root):
    out.mkdir(parents=True, exist_ok=False)
    manifest, code, fn = bind_live(out, root)
    check_models(out, lean, manifest, code)
    rust, elf = link_mir(out, fn)
    count, boundary, mutant = check_machine(out, lean, elf)
    interfaces = {f"{name}{suffix}": digest(
        (root / "bazel-bin/library" / name / (name + suffix)).read_bytes())
        for name in LIBS for suffix in (".rti", ".rtc")}
    result = {
        "source_sha256": EXPECTED["source_sha256"],
        "artifact_sha256": EXPECTED["artifact_sha256"],
        "function_id": manifest["function_id"],
        "live_compiler_byte_identical": True,
        "upstream_binary_sha256": COMPILER_SHA,
        "interface_sha256": interfaces,
        "rust_from_decoded_mir_sha256": digest(rust.read_bytes()),
        "elf_sha256": digest(elf.read_bytes()),
        "mutant_elf_sha256": digest(mutant.read_bytes()),
        "rustc": subprocess.check_output(["rustc", "-vV"], text=True).strip(),
        "qemu_precondition_cases": count,
        "qemu_zero_limit_cases": boundary,
        "source_to_mir_proved": False,
        "wire_decoder_proved": False,
        "source_annotation_scan_matches": True,
        "compiler_elaborated_contract_correspondence": "separate proof layer",
        "lean_direct_mir_to_machine": "kernel-checked",
        "lean_contract_interpretation_to_machine": "kernel-checked",
        "scope": "clamp leaf return; main smoke driver excluded; no hardware claim",
    }
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--lean", default=os.getenv("LEAN", "lean"))
    p.add_argument("--rattle-root", type=Path, required=True)
    args = p.parse_args()
    replay(args.out.resolve(), args.lean, args.rattle_root.resolve())


if __name__ == "__main__":
    main()
