"""Fixed-count loop source and two linked ELF paths, including a real back edge.

The existing scalar Rattle2Rust frontend unrolls the loop before emitting Rust.
A second transparent attribute/ABI-only translation preserves the loop body in
Rust and exercises the machine validator on genuinely cyclic compiled code.
Both linked files are independently validated against the same source fold.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil

from r2r.front import parse
from r2r.build import build, code, compile_rs, link, qemu, vectors
from replay import checked, audit, sha

HERE = Path(__file__).resolve().parent
FUEL = 512
COUNTS = (3, 8, 32)


def source(n):
    return f"""#[total]
pub fn counter(x: u32, y: u32) -> u32 {{
    let mut acc = x;
    for i in 0..{n} {{
        acc = (acc ^ y).wrapping_add(i);
    }}
    acc
}}
"""


def back_edges(raw):
    total = 0
    for pc in range(0, len(raw), 4):
        word = int.from_bytes(raw[pc:pc+4], "little")
        # B-type signed offset MSB; a negative immediate implies a back edge.
        total += (word & 0x7f) == 0x63 and (word >> 31) == 1
    return total


def main():
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lean = os.environ.get("LEAN", "lean")
    env = {**os.environ, "LEAN_PATH": str(out)}
    for module, path in [
        ("Composition", HERE.parent / "campaign5" / "Composition.lean"),
        ("Symbolic", HERE / "Symbolic.lean"),
        ("Source", HERE / "Source.lean"),
        ("StaticLoop", HERE / "StaticLoop.lean"),
    ]:
        shutil.copyfile(path, out / (module + ".lean"))
    log = "".join(checked([lean, "-o", module + ".olean", "./" + module + ".lean"], out, env)
                  for module in ("Composition", "Symbolic", "Source", "StaticLoop"))
    audit(log, ["Campaign6." + n for n in ("closedEval_correct", "knownCmp_correct",
                                            "symbolicBounded_correct", "certified_bounded_elf",
                                            "composed_bounded_partial", "loop_source_elf_correct")])
    images = ["import StaticLoop", "namespace Campaign6", "set_option maxRecDepth 32000"]
    generator = ["import LoopImages", "open Campaign6", "set_option maxRecDepth 32000"]
    generated = ["import LoopImages", "namespace Campaign6", "set_option maxRecDepth 32000",
                 "set_option maxHeartbeats 12000000", "set_option linter.unusedSimpArgs false"]
    report = {}
    ids = []
    for n in COUNTS:
        folder = out / str(n)
        folder.mkdir()
        raw_source = folder / "source.rt"
        raw_source.write_text(source(n))
        fs = parse(raw_source.read_text())
        cases = vectors(fs[0])
        # Actual existing R2R front-end path.
        unrolled = build(fs, folder / "rattle2rust", "rv32im")["counter"]
        # Transparent translation preserves the entire loop body, not a
        # separately written loop. Use the same pinned compiler and linker.
        direct_dir = folder / "direct_rust"
        direct_dir.mkdir()
        rust = direct_dir / "source.rs"
        rust.write_text("#![no_std]\n" + source(n).replace("#[total]\n", "").replace(
            "pub fn counter", '#[no_mangle]\npub extern "C" fn counter'))
        obj, direct = direct_dir / "rv32im.o", direct_dir / "counter.elf"
        compile_rs(rust, obj, "rv32im")
        link(obj, direct, "counter", "rv32im")
        for path, elf, rustfile in [
            ("rattle2rust", unrolled, unrolled.parent / "program.rs"),
            ("direct_rust", direct, rust),
        ]:
            key = f"{path}_{n}"
            i = len(ids)
            ids.append((i, n, key, path))
            _, raw_code = code(elf)
            edges = back_edges(raw_code)
            if path == "direct_rust" and edges == 0:
                raise AssertionError("Expected actual compiled backward branch")
            report[key] = {"case": n, "source_sha256": sha(raw_source), "rust_sha256": sha(rustfile),
                           "elf_sha256": sha(elf), "code_size": len(raw_code),
                           "back_edges": edges, "qemu_cases": qemu(elf, cases, "rv32im")}
            images += [
                f'def raw{i} : String := include_str "{raw_source.relative_to(out)}"',
                "open Lean in",
                f'elab "loop_image_{i}" : term => do',
                f'  let data := (← IO.FS.readBinFile "{elf.relative_to(out)}").data.toList',
                '  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))',
                f'def image{i} : List Nat := loop_image_{i}',
            ]
            generator += [
                f'#eval match boundedCertificate image{i} {FUEL} with',
                f'  | some e => "CERT{i}=" ++ leanExpr e',
                f'  | none => "REJECT{i}"',
            ]
    images.append("end Campaign6")
    (out / "LoopImages.lean").write_text("\n".join(images) + "\n")
    log += checked([lean, "-o", "LoopImages.olean", "./LoopImages.lean"], out, env)
    (out / "Derive.lean").write_text("\n".join(generator) + "\n")
    cert_log = checked([lean, "./Derive.lean"], out, env)
    # #eval line wrapping can put the quoted result on an indented line.
    certs = {int(m.group(1)): m.group(2) for line in cert_log.splitlines()
             if (m := re.fullmatch(r'"CERT(\d+)=(.+)"', line.strip()))}
    if set(certs) != {i for i, _, _, _ in ids}:
        raise AssertionError(("Missing loop certificates", cert_log))
    audited = []
    for i, n, key, path in ids:
        generated += [
            f'def cert{i} : Expr := {certs[i]}',
            f'theorem loopAccepted{i} : boundedCertificate image{i} {FUEL} = some cert{i} := by rfl',
            f'theorem loopSource{i} : renderLoopSource {n} = some raw{i} := by rfl',
            f'theorem loopEquivalent{i} (regs : RegFile) : eval regs cert{i} = sourceLoop {n} (regs 10) (regs 11) := by',
            f'  simp [cert{i}, eval, bin, sourceLoop, List.range, List.range.loop, BitVec.xor_assoc, BitVec.sub_eq_add_neg]',
            f'theorem loopUniversal{i} (regs : RegFile) : runElf image{i} {FUEL} regs = some (sourceLoop {n} (regs 10) (regs 11)) :=',
            f'  (loop_source_elf_correct {n} raw{i} image{i} cert{i} {FUEL} loopSource{i} loopAccepted{i} loopEquivalent{i} regs).2',
        ]
        for theorem in ("loopAccepted", "loopSource", "loopEquivalent", "loopUniversal"):
            generated.append(f"#print axioms {theorem}{i}")
            audited.append(f"Campaign6.{theorem}{i}")
        if path == "direct_rust":
            generated += [
                f"example : certificate image{i} {FUEL} = none := by rfl",
                f"example : boundedCertificate image{i} 1 = none := by rfl",
            ]
        report[key]["certificate"] = certs[i]
    generated += [
        # Initial-register-dependent loop cannot be pruned even with fuel.
        "example : symbolicBounded [.branch .eq 10 11 0, .ret] 20 0 Expr.input = none := by rfl",
        "example : symbolicBounded [.jump 0] 20 0 Expr.input = none := by rfl",
        "example : renderLoopSource 33 = none := by rfl",
        "end Campaign6",
    ]
    (out / "LoopFixtures.lean").write_text("\n".join(generated) + "\n")
    fixture_log = checked([lean, "./LoopFixtures.lean"], out, env)
    audit(fixture_log, audited)
    (out / "lean.audit").write_text(log + cert_log + fixture_log)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
