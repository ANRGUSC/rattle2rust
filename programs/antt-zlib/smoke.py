"""Low-memory execution control. This path performs NO proof checking."""

import argparse
import ast
import json
from pathlib import Path
import resource
import signal
import subprocess
import tempfile

from export import COMPILER, REVISION, TARGET, check_inputs, exercise, require, sha256


def graph(root, program="round_trip"):
    """Read only the static Rattle declarations of the pinned lean-zip graph."""
    crates = {}

    def add(folder):
        if folder == "examples/zlib:codec":
            folder = "examples/zlib/variants/lean_zip"
        tree = ast.parse((root / folder / "BUILD.bazel").read_text())
        [rule] = [c for c in ast.walk(tree) if isinstance(c, ast.Call)
                  and isinstance(c.func, ast.Name) and c.func.id in {"rattle_library", "rattle_binary"}]
        attrs = {kw.arg: ast.literal_eval(kw.value) for kw in rule.keywords
                 if kw.arg in ("name", "uses_core", "deps")}
        name = attrs["name"]
        if name not in crates:
            deps = [add("library/core")] if attrs.get("uses_core", True) else []
            deps.extend(add(label.removeprefix("//")) for label in attrs.get("deps", []))
            file = "main.rt" if rule.func.id == "rattle_binary" else "lib.rt"
            crates[name] = (folder + "/src/" + file, deps)
        return name

    require(program in ("round_trip", "compress", "decompress"), "unexpected program")
    add(TARGET.removeprefix("//").rsplit("/", 1)[0] + "/" + program)
    require(len(crates) == (20 if program == "round_trip" else 21) and "lean_inflate" in crates and "lean_deflate" in crates,
            "unexpected crate closure")
    return crates


def memory_probe(binary):
    """Vary the whole process's virtual address space. Never treat SIGSEGV as an abort."""
    rows = []
    for mib in (512, 270, 269, 271, 272, 273, 274, 275, 276):
        def limit():
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            resource.setrlimit(resource.RLIMIT_AS, (mib << 20, mib << 20))
        status = subprocess.run([binary, b"A" * 40000], timeout=60, capture_output=True,
                                preexec_fn=limit).returncode
        rows.append({"address_space_mib": mib, "returncode": status})
        if mib == 512:
            require(status == 0, "generous limit control failed")
        elif status == -signal.SIGTRAP:
            return rows
        else:
            require(status == 0, f"unexpected termination {status} at {mib} MiB")
    raise ValueError(f"no SIGTRAP observed on this host: {rows}")


def smoke(root, compiler, memory):
    check_inputs(root, compiler)
    crates = graph(root)
    stdlib = ",".join(k for k, (p, _) in crates.items() if p.startswith("library/"))
    cmd = [compiler, "build", "--unproved", "--threads", "1", "--crate-name", "round_trip",
           "--library-crates", stdlib]

    def compile_to(output, main):
        inputs = [name + "=" + ",".join([str(main) if name == "round_trip" else path, *deps])
                  for name, (path, deps) in crates.items()]
        subprocess.run([*cmd, "--output", output, *inputs], cwd=root, check=True)

    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "original"
        main = root / crates["round_trip"][0]
        compile_to(binary, main)
        report = {"scope": "unproved native execution only", "revision": REVISION,
                  "compiler_sha256": COMPILER, "crates": list(crates), "elf_sha256": sha256(binary),
                  "executions": exercise(binary)}
        if memory:
            report["resource_probe"] = memory_probe(binary)
        # Invert the application's own byte comparison in an isolated negative control.
        source = main.read_text()
        require(source.count("== data") == 1, "ambiguous mutation")
        changed = Path(tmp) / "main.rt"
        changed.write_text(source.replace("== data", "!= data"))
        mutant = Path(tmp) / "mutant"
        compile_to(mutant, changed)
        status = subprocess.run([mutant, "hello"], timeout=60, capture_output=True).returncode
        require(status == 1, "inverted comparison did not detect a mismatch")
        report["inverted_comparison_exit"] = status
    check_inputs(root, compiler)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--memory", action="store_true", help="also test Linux RLIMIT_AS and SIGTRAP")
    args = parser.parse_args()
    print(json.dumps(smoke(args.workspace.resolve(), args.compiler.resolve(), args.memory), indent=2))
