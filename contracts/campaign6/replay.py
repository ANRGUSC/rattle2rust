"""Replay exact source and actual Rust-linked RV32IM machine bytes.

The proof generator cannot authorize an incorrect certificate: each exported
expression is recomputed against the independently parsed ELF by Lean's
kernel. QEMU checks source vectors independently of the Lean execution.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import random
import shutil
import subprocess

from r2r.front import parse
from r2r.build import build, code, qemu, vectors

HERE = Path(__file__).resolve().parent
FUEL = 32

# Independent typed source expression and raw Rattle text. Their agreement is
# checked by the Lean exact recognizer; no trusted Python AST conversion.
FIXTURES = {
    "mix": (
        "((x).wrapping_add(y) ^ z)",
        "(.op .xor (.op .add (.input 10) (.input 11)) (.input 12))",
    ),
    "choose": (
        "(if x < y { (x).wrapping_sub(z) } else { (y ^ z) })",
        "(.ite .ltu (.input 10) (.input 11) (.op .sub (.input 10) (.input 12))"
        " (.op .xor (.input 11) (.input 12)))",
    ),
    "select": (
        "(if x == y { z } else { x })",
        "(.ite .eq (.input 10) (.input 11) (.input 12) (.input 10))",
    ),
    "smaller": (
        "(if x < y { x } else { y })",
        "(.ite .ltu (.input 10) (.input 11) (.input 10) (.input 11))",
    ),
    "shifts": (
        "((x).wrapping_shl(3) ^ (y).wrapping_shr(5))",
        "(.op .xor (.op .shl (.input 10) (.lit 3)) (.op .shr (.input 11) (.lit 5)))",
    ),
    "branchmix": (
        "(if x < y { (x ^ z) } else { (y).wrapping_add(z) })",
        "(.ite .ltu (.input 10) (.input 11) (.op .xor (.input 10) (.input 12))"
        " (.op .add (.input 11) (.input 12)))",
    ),
    "constant": (
        "(x).wrapping_add(12345)",
        "(.op .add (.input 10) (.lit 12345))",
    ),
    "nested": (
        "(if x < y { (if y == z { (x ^ z) } else { (x).wrapping_add(y) }) } else { (y).wrapping_sub(z) })",
        "(.ite .ltu (.input 10) (.input 11) (.ite .eq (.input 11) (.input 12)"
        " (.op .xor (.input 10) (.input 12)) (.op .add (.input 10) (.input 11)))"
        " (.op .sub (.input 11) (.input 12)))",
    ),
    "product": (
        "((x).wrapping_mul(y) & z)",
        "(.op .band (.op .mul (.input 10) (.input 11)) (.input 12))",
    ),
    "selectequal": (
        "(if x == y { z } else { x })",
        "selectExpr",
    ),
}


def source(name, expression):
    if name == "selectequal":
        return (
            "#[total]\npub fn selectequal(x: u32, y: u32, z: u32) -> u32\n"
            "    requires { x ≡ y }\n    ensures { result ≡ z }\n"
            "{\n    " + expression + "\n}\n"
        )
    return f"#[total]\npub fn {name}(x: u32, y: u32, z: u32) -> u32 {{\n    {expression}\n}}\n"


def checked(cmd, cwd, env):
    result = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True,
                            text=True, check=False, timeout=300)
    log = result.stdout + result.stderr
    if result.returncode or "sorryAx" in log or "declaration uses 'sorry'" in log:
        raise RuntimeError(f"{cmd} failed:\n{log}")
    return log


def audit(log, required):
    found = set()
    for line in log.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not match:
            continue
        found.add(match.group(1))
        axioms = set(filter(None, (match.group(2) or "").replace(" ", "").split(",")))
        if axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise AssertionError((match.group(1), axioms))
    if missing := set(required) - found:
        raise AssertionError(("Missing theorem audits", missing, log))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lean = os.environ.get("LEAN", "lean")
    for name, path in [
        ("Composition.lean", HERE.parent / "campaign5" / "Composition.lean"),
        ("Symbolic.lean", HERE / "Symbolic.lean"),
        ("Source.lean", HERE / "Source.lean"),
        ("Controls.lean", HERE / "Controls.lean"),
    ]:
        shutil.copyfile(path, out / name)
    env = {**os.environ, "LEAN_PATH": str(out)}
    log = ""
    for module in ["Composition", "Symbolic", "Source"]:
        log += checked([lean, "-o", module + ".olean", "./" + module + ".lean"], out, env)
    log += checked([lean, "./Controls.lean"], out, env)
    audit(log, ["Campaign6." + n for n in ["symbolic_correct", "certified_elf", "composed",
                                            "composed_every_return", "source_elf_correct",
                                            "composed_partial", "select_satisfies"]])
    images = ["import Source", "namespace Campaign6", "set_option maxRecDepth 32000",
              "set_option maxHeartbeats 12000000"]
    generator = ["import Images", "open Campaign6", "set_option maxRecDepth 32000"]
    generated = ["import Images", "namespace Campaign6", "set_option maxRecDepth 32000",
                 "set_option maxHeartbeats 12000000",
                 "set_option linter.unusedSimpArgs false"]
    report = {}
    for index, (name, (expression, src_expression)) in enumerate(FIXTURES.items()):
        text = source(name, expression)
        path = out / (name + ".rt")
        path.write_text(text)
        functions = parse(text)
        elf = build(functions, out / name, "rv32im")[name]
        cases = vectors(functions[0])
        if name == "selectequal":
            rows = [(0, 0), (2**32-1, 0), (2**31, 2**32-1)]
            rng = random.Random(9123)
            rows.extend((rng.randrange(2**32), rng.randrange(2**32)) for _ in range(64))
            cases.extend(((x, x, z), z) for x, z in rows)
        # Force both comparisons to be exercised for all uncontracted
        # conditional fixtures; expected values arise from the existing
        # independent Rattle interpreter, not the machine expression.
        from r2r.semantics import run
        if name != "selectequal":
            cases.extend((row, int(run(functions[0].body, dict(zip(functions[0].args, row)))))
                         for row in [(0, 1, 1), (3, 2, 7), (8, 8, 9), (0, 1, 2)])
        count = qemu(elf, cases, "rv32im")
        relative = elf.relative_to(out).as_posix()
        images += [
            f'def raw{index} : String := include_str "{name}.rt"',
            f'def src{index} : Expr := {src_expression}',
            "open Lean in",
            f'elab "fixture_elf_{index}" : term => do',
            f'  let data := (← IO.FS.readBinFile "{relative}").data.toList',
            '  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))',
            f'def image{index} : List Nat := fixture_elf_{index}',
        ]
        generator += [
            f'#eval match certificate image{index} {FUEL} with',
            f'  | some e => "CERT{index}=" ++ leanExpr e',
            f'  | none => "REJECT{index}"',
        ]
        _, raw_code = code(elf)
        branch_count = sum((int.from_bytes(raw_code[i:i+4], "little") & 127) == 0x63
                           for i in range(0, len(raw_code), 4))
        report[name] = {
            "source_sha256": sha(path), "elf_sha256": sha(elf), "rust_sha256": sha(elf.parent / "program.rs"),
            "code_size": len(raw_code), "branch_count": branch_count, "qemu_cases": count,
        }
    images.append("end Campaign6")
    (out / "Images.lean").write_text("\n".join(images) + "\n")
    log += checked([lean, "-o", "Images.olean", "./Images.lean"], out, env)
    (out / "Derive.lean").write_text("\n".join(generator) + "\n")
    cert_log = checked([lean, "./Derive.lean"], out, env)
    certificates = {}
    for line in cert_log.splitlines():
        match = re.fullmatch(r'"CERT(\d+)=(.+)"', line)
        if match:
            certificates[int(match.group(1))] = match.group(2)
    if set(certificates) != set(range(len(FIXTURES))):
        raise AssertionError(("Missing certificates", cert_log))
    audited = []
    for index, name in enumerate(FIXTURES):
        generated += [
            f'def cert{index} : Expr := {certificates[index]}',
            f'theorem accepted{index} : certificate image{index} {FUEL} = some cert{index} := by rfl',
            f'theorem equivalent{index} (regs : RegFile) : eval regs cert{index} = eval regs src{index} := by',
            f'  simp [cert{index}, src{index}, selectExpr, eval, bin, cmp, BitVec.add_comm, BitVec.mul_comm, BitVec.xor_comm, BitVec.and_comm] <;> bv_decide',
        ]
        if name == "selectequal":
            generated += [
                f'theorem source{index}_recognized : raw{index} = selectText := by rfl',
                f'theorem image{index}_contract (regs : RegFile) (h : selectContract.pre regs) :',
                f'    ∃ r, runElf image{index} {FUEL} regs = some r ∧ selectContract.post regs r := by',
                f'  exact composed src{index} cert{index} image{index} {FUEL} selectContract selectContract',
                f'    accepted{index} equivalent{index} ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩ select_satisfies regs h',
                f'#print axioms image{index}_contract',
            ]
            audited.append(f"Campaign6.image{index}_contract")
        else:
            generated += [
                f'theorem source{index}_recognized : renderSource "{name}" 3 src{index} = some raw{index} := by rfl',
                f'theorem image{index}_correct (regs : RegFile) : runElf image{index} {FUEL} regs = some (eval regs src{index}) :=',
                f'  (source_elf_correct "{name}" 3 src{index} cert{index} raw{index} image{index} {FUEL}',
                f'    source{index}_recognized accepted{index} equivalent{index} regs).2',
                f'#print axioms image{index}_correct',
            ]
            audited.append(f"Campaign6.image{index}_correct")
        generated += [f"#print axioms accepted{index}", f"#print axioms equivalent{index}",
                      f"#print axioms source{index}_recognized"]
        audited.extend(f"Campaign6.{n}{index}" for n in ("accepted", "equivalent"))
        audited.append(f"Campaign6.source{index}_recognized")
        report[name]["certificate"] = certificates[index]
    generated += [
        "example : certificate (0 :: image0.drop 1) 32 = none := by rfl",
        "example : certificate (image0.take 51) 32 = none := by rfl",
        "example : certificate image1 1 = none := by rfl",
        "example : certificate image0 32 ≠ some (.lit 0) := by decide",
        "def badCode := image0.set (Campaign5.readLE image0 56 4) 0x73",
        "example : certificate badCode 32 = none := by rfl",
        "def wrongOp := image0.set (Campaign5.readLE image0 56 4 + 1) 0xc5",
        "example : certificate wrongOp 32 ≠ some cert0 := by decide",
        'example : renderSource "mix" 3 src0 ≠ some (raw0 ++ " ") := by decide',
        "end Campaign6",
    ]
    (out / "Fixtures.lean").write_text("\n".join(generated) + "\n")
    fixture_log = checked([lean, "./Fixtures.lean"], out, env)
    audit(fixture_log, audited)
    if report["choose"]["branch_count"] == 0 or report["nested"]["branch_count"] < 2:
        raise AssertionError(("Expected actual machine branches", report))
    (out / "lean.audit").write_text(log + cert_log + fixture_log)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
