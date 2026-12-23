"""Replay byte-locked compiler-produced fixtures and kernel-check their semantics.

With --rattle-root, re-emit both bodies artifacts from the exact source using
the hash-checked upstream binary and demand byte identity. Otherwise replay
the archived bytes only, with a clearly labeled offline evidence result.
"""
from __future__ import annotations

import argparse
import copy
import inspect
import json
import os
from pathlib import Path
import subprocess

from extract import Adapter, DECODER_PIN, Rejected, bind, digest, lean_module, require
from rattlec.mir_codec import MirError, decode
from rattlec.analyze import build
from build_interfaces import COMPILER_SHA, LIBS, build_interfaces

HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures"
PROVENANCE = json.loads((FIXTURES / "provenance.json").read_text())

LAWS = {
    "Increment": r"""
theorem exact (x : BitVec 8) :
    body.run (inputs [x]) =
      (if x.toNat < 255 then some (x + 1) else none) := by
  simp [body, Code.run, Expr.eval, inputs, wordOp, update]
  split <;> split <;> simp_all <;> omega

example : body.run (inputs [255]) = none := by decide
example : body.run (inputs [254]) = some 255 := by decide
""",
    "Choose": r"""
theorem exact (x y : BitVec 32) :
    body.run (inputs [x, y]) =
      some (if x.toNat < y.toNat then x ^^^ y else y) := by
  simp [body, Code.run, Expr.eval, inputs, wordOp, update, compareWord]
  split <;> simp_all

example : body.run (inputs [1, 3]) = some 2 := by decide
example : body.run (inputs [3, 1]) = some 1 := by decide
example : body.run (inputs [0xffffffff, 0xffffffff]) = some 0xffffffff := by decide
""",
}


def run_lean(lean, work, source, module=False, expect_failure=None):
    env = dict(os.environ, LEAN_PATH=str(work))
    args = [lean, "-DwarningAsError=true"]
    if module:
        args += ["-o", str(work / (source.stem + ".olean"))]
    args.append(str(source))
    result = subprocess.run(args, cwd=source.parent, env=env, check=False, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    with (work / "lean.audit").open("a") as audit:
        audit.write(f"{source.name}: exit={result.returncode}\n{result.stdout}\n")
    if expect_failure:
        require(result.returncode != 0 and expect_failure in result.stdout,
                f"mutation did not fail at proof obligation: {result.stdout}")
    else:
        require(result.returncode == 0 and "sorryAx" not in result.stdout, result.stdout)
    print(source.name, "expected failure" if expect_failure else result.stdout.strip(), flush=True)


def rejected(action, error, label):
    try:
        action()
    except error:
        print("rejected:", label, flush=True)
        return
    raise AssertionError(f"negative control accepted: {label}")


def verify_bytes(source, data, expected):
    require(digest(source) == expected["source_sha256"], "source hash mismatch")
    require(digest(data) == expected["artifact_sha256"], "bodies hash mismatch")


def verify_decoder():
    location = Path(inspect.getfile(decode)).resolve().parent
    head = subprocess.check_output(["git", "-C", str(location), "rev-parse", "HEAD"], text=True).strip()
    require(head == DECODER_PIN, "wrong rattlec decoder checkout")
    changes = subprocess.check_output(["git", "-C", str(location), "status", "--porcelain",
                                       "--untracked-files=no"], text=True)
    require(not changes.strip(), "modified tracked rattlec files")


def replay(out, lean, root):
    verify_decoder()
    out.mkdir(parents=True, exist_ok=False)
    results = {}
    binary = build_interfaces(root) if root else None

    # The Lean model is also separately audited. Use an independent reduced
    # file rather than requiring a pre-existing built Lean package.
    model = out / "Mir.lean"
    model.write_bytes((HERE / "Mir.lean").read_bytes())
    run_lean(lean, out, model, module=True)
    structured = out / "Structured.lean"
    structured.write_bytes((HERE / "Structured.lean").read_bytes())
    run_lean(lean, out, structured, module=True)

    for name, expected in PROVENANCE["fixtures"].items():
        source = FIXTURES / (name + ".rt")
        data = bytes.fromhex((FIXTURES / (name + ".rtb.hex")).read_text())
        verify_bytes(source.read_bytes(), data, expected)
        archive = out / (name + ".rtb")
        archive.write_bytes(data)
        source_copy = out / (name + ".rt")
        source_copy.write_bytes(source.read_bytes())
        if root:
            live = out / ("live-" + name)
            build(source, live, root, binary)
            verify_bytes((live / "source.rt").read_bytes(), (live / "crate.rtb").read_bytes(), expected)
            require((live / "crate.rtb").read_bytes() == data, "not byte-identical live MIR")
            print("live byte-identical:", name, flush=True)

        manifest, code = bind(source_copy, archive, expected["function"])
        for key in ("source_sha256", "artifact_sha256", "function_id", "width"):
            require(manifest[key] == expected[key], f"fixture {key} mismatch")
        module = expected["module"]
        ns = "Campaign6.Mir.Fixture" + module
        rendered = lean_module(manifest, code, suffix=module)
        rendered += f"\nnamespace {ns}\nopen Campaign6.Mir\n" + LAWS[module]
        rendered += f"\n#print axioms exact\nend {ns}\n"
        lean_file = out / (module + ".lean")
        lean_file.write_text(rendered)
        run_lean(lean, out, lean_file, module=True)
        (out / (name + ".manifest.json")).write_text(json.dumps(manifest, indent=2) + "\n")

        rejected(lambda: verify_bytes(source.read_bytes() + b" ", data, expected),
                 Rejected, "changed source")
        damaged = bytearray(data)
        damaged[-1] ^= 1
        rejected(lambda: decode(bytes(damaged)), MirError, "altered bodies checksum")
        rejected(lambda: bind(source_copy, archive, "rattle_preview::main"),
                 Rejected, "unsupported call in main")

        fn = next(fn for fn in decode(data)["functions"] if fn["id"] == expected["function_id"])
        bad = copy.deepcopy(fn)
        bad["body"][0]["args"][0] = len(fn["parameters"] + fn["variables"])
        rejected(lambda: Adapter(bad).generate(bad), Rejected, "invalid destination")

        if module == "Choose":
            rejected(lambda: bind(source_copy, archive, "rattle_preview::mix"),
                     Rejected, "wrapping_add lowers to unsupported Call")
            bad_lean = out / "ChooseNegative.lean"
            require("(.bin .bxor" in rendered, "mutation target absent")
            # Preserve the universal specification but alter the emitted MIR body.
            # Drop examples so failure must originate from the universal law.
            mutant = rendered.replace("(.bin .bxor", "(.bin .bor")
            mutant = "\n".join(line for line in mutant.splitlines() if not line.startswith("example :"))
            bad_lean.write_text(mutant)
            run_lean(lean, out, bad_lean, expect_failure="unsolved goals")
            # Replacing both rendered occurrences above keeps the structured
            # and CPS bodies mutually consistent; only the independent law fails.
            # Independently mutate just the source tree: the flattening certificate
            # must then fail by kernel reduction, before the result law.
            flatten_bad = out / "ChooseFlattenNegative.lean"
            flatten_mutant = "\n".join(
                line.replace("(.bin .bxor", "(.bin .bor")
                if line.startswith("def rawBody ") else line
                for line in rendered.splitlines()
            )
            flatten_bad.write_text(flatten_mutant + "\n")
            run_lean(lean, out, flatten_bad, expect_failure="Tactic `rfl` failed")
        results[name] = {"manifest": manifest, "fresh_compiler_byte_identical": bool(root)}

    control = out / "FaultControls.lean"
    control.write_text("""import Structured
open Campaign6.Mir

-- Keeping the evaluation of an unused result is semantically necessary.
def deadOverflow : Code 8 :=
  .assign (t := .word) 1 (.bin .add (.var 0) (.word 1)) (.ret (.word 0))

example : deadOverflow.run (inputs [255]) = none := by decide
example : (deadOverflow.compile (fun _ n => .var n)).run (inputs [255]) = none := by decide
example : deadOverflow.run (inputs [254]) = some 0 := by decide
example : (Code.ret (.var 5) : Code 8).run (inputs []) = none := by decide

-- Nested exits count only lexical blocks, not sequences or conditionals.
-- Exit 1 skips the remainder of both the inner and outer block.
def nestedBlocks : Stmt 8 :=
  .seq
    (.block (.seq
      (.block (.seq (.exit 1) (.ret (.word 99))))
      (.ret (.word 88))))
    (.ret (.word 7))

example : nestedBlocks.run (inputs []) = some 7 := by decide
example : nestedBlocks.flatten.run (inputs []) = some 7 := by decide
example : (Stmt.exit 0 : Stmt 8).run (inputs []) = none := by decide
example : (Stmt.skip : Stmt 8).run (inputs []) = none := by decide
""")
    run_lean(lean, out, control, module=True)
    interfaces = {}
    if root:
        for lib in LIBS:
            for ext in (".rti", ".rtc"):
                file = root / "bazel-bin/library" / lib / (lib + ext)
                interfaces[f"{lib}{ext}"] = digest(file.read_bytes())
    result = {"upstream_binary_sha256": COMPILER_SHA if root else None,
              "interface_sha256": interfaces,
              "evidence": "live-byte-identical" if root else "offline-archived-replay",
              "fixtures": results, "proofs": "kernel-checked", "structured_flattening": "kernel-checked",
              "source_to_mir_proved": False, "wire_decoder_proved": False,
              "source_contracts_proved": False, "qemu": "not run here"}
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--lean", default=os.getenv("LEAN", "lean"))
    parser.add_argument("--rattle-root", type=Path)
    args = parser.parse_args()
    replay(args.out.resolve(), args.lean, args.rattle_root.resolve() if args.rattle_root else None)


if __name__ == "__main__":
    main()
