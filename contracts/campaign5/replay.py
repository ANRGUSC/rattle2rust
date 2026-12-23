"""Build real Rattle2Rust leaf executables, test in QEMU, validate exact ELF
bytes in Lean. Refuse compiler output outside the explicit machine fragment."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess

from r2r.front import parse
from r2r.build import build, qemu, vectors

HERE = Path(__file__).resolve().parent

FIXTURES = {
    "add": (["wrapAdd"], "(x).wrapping_add(y)"),
    "sub": (["wrapSub"], "(x).wrapping_sub(y)"),
    "mul": (["wrapMul"], "(x).wrapping_mul(y)"),
    "xor": (["xor"], "(x ^ y)"),
    "and_bits": (["and"], "(x & y)"),
    "or_bits": (["or"], "(x | y)"),
    "chain": (["wrapAdd", "xor", "wrapSub"], "(((x).wrapping_add(y) ^ y)).wrapping_sub(y)"),
    "equal_sub": (["wrapSub"], "(x).wrapping_sub(y)"),
}


def source(name, expression):
    if name == "equal_sub":
        return "#[total]\npub fn equal_sub(x: u32, y: u32) -> u32\n    requires { x ≡ y }\n    ensures { result ≡ 0 }\n{\n    (x).wrapping_sub(y)\n}\n"
    return f"#[total]\npub fn {name}(x: u32, y: u32) -> u32 {{\n    {expression}\n}}\n"


def checked(cmd, cwd, env=None):
    completed = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, check=False)
    if completed.returncode or "sorryAx" in completed.stdout or "sorryAx" in completed.stderr:
        raise RuntimeError(f"{' '.join(map(str, cmd))} failed:\n{completed.stdout}\n{completed.stderr}")
    return completed.stdout + completed.stderr


def audit(log, required):
    found = set()
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        if not m:
            continue
        found.add(m.group(1))
        axioms = set(filter(None, (m.group(2) or "").replace(" ", "").split(",")))
        if axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise AssertionError((m.group(1), axioms))
    missing = set(required) - found
    if missing:
        raise AssertionError(("Missing theorem audits", missing, log))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lean = os.environ.get("LEAN", "lean")
    shutil.copyfile(HERE / "Composition.lean", out / "Composition.lean")
    shutil.copyfile(HERE / "Controls.lean", out / "Controls.lean")
    env = {**os.environ, "LEAN_PATH": str(out)}
    log = checked([lean, "-o", "Composition.olean", "./Composition.lean"], out, env)
    audit(log, ["Campaign5." + n for n in ("lowering_correct", "machineEval_correct",
          "validated_correct", "validated_elf_correct", "composed", "composed_every_return",
          "decode_execution", "validated_elf_execution", "validated_source_correct",
          "equalSub_satisfies", "equalSub_image")])
    log += checked([lean, "./Controls.lean"], out, env)
    generated = ["import Composition", "namespace Campaign5", "set_option maxRecDepth 32000",
                 "set_option maxHeartbeats 12000000"]
    audits = []
    report = {}
    for index, (name, (ops, expression)) in enumerate(FIXTURES.items()):
        text = source(name, expression)
        rt = out / (name + ".rt")
        rt.write_text(text)
        functions = parse(text)
        elf = build(functions, out / name, "rv32im")[name]
        cases = vectors(functions[0])
        if name == "equal_sub":
            cases.extend([((x, x), 0) for x in (0, 1, 2, 3, 255, 65535, 2**31, 2**32-1)])
        trials = qemu(elf, cases, "rv32im")
        # Read the actual linked ELF in Lean; no trusted .text extraction.
        # The independent selector checks headers and requires the complete RX
        # segment to decode to the intended operation sequence and final ret.
        relative = elf.relative_to(out).as_posix()
        op_text = "[" + ", ".join("." + op for op in ops) + "]"
        generated.extend([
            f'def source{index} : String := include_str "{name}.rt"',
            f'def p{index} : Program := {op_text}',
            f'theorem source{index}_recognized : source{index} = ' + ('equalSubText' if name == "equal_sub" else f'renderSource "{name}" p{index}') + ' := by rfl',
            "open Lean in",
            f'elab "fixture_elf_{index}" : term => do',
            f'  let data := (← IO.FS.readBinFile "{relative}").data.toList',
            '  Meta.mkListLit (mkConst ``Nat) (data.map (fun b => mkNatLit b.toNat))',
            f'def image{index} : List Nat := fixture_elf_{index}',
            f'theorem fixture{index}_accepted : validateElf p{index} image{index} = true := by rfl',
            f'theorem fixture{index}_universal (x y : W) :',
            f'    runElf image{index} x y = some (sourceEval p{index} x y) :=',
            f'  validated_elf_correct p{index} image{index} fixture{index}_accepted x y',
            f'#print axioms source{index}_recognized',
            f'#print axioms fixture{index}_accepted',
            f'#print axioms fixture{index}_universal',
        ])
        if name == "equal_sub":
            generated.extend([
                f'theorem fixture{index}_contract (x y : W) (pre : x = y) :',
                f'    runElf image{index} x y = some 0 :=',
                f'  equalSub_image image{index} fixture{index}_accepted x y pre',
                f'#print axioms fixture{index}_contract',
            ])
            audits.append(f"Campaign5.fixture{index}_contract")
        audits.extend(f"Campaign5.{n}" for n in (f"source{index}_recognized",
                      f"fixture{index}_accepted", f"fixture{index}_universal"))
        report[name] = {"source_sha256": hashlib.sha256(rt.read_bytes()).hexdigest(),
                        "elf_sha256": hashlib.sha256(elf.read_bytes()).hexdigest(),
                        "qemu_cases": trials, "ops": ops}
    generated.extend([
        "example : validateElf p0 (0 :: image0.drop 1) = false := by rfl",
        "example : validateElf p0 (image0.take 51) = false := by rfl",
        "example : validateElf [.wrapSub] image0 = false := by rfl",
        "end Campaign5",
    ])
    (out / "Fixtures.lean").write_text("\n".join(generated) + "\n")
    fixture_log = checked([lean, "./Fixtures.lean"], out, env)
    audit(fixture_log, audits)
    (out / "lean.audit").write_text(log + fixture_log)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
