"""Build and capture upstream's checked Zlib application in a fresh Bazel output base."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from evidence import export_mir, export_objects, require, sha256, source_index


REVISION = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
ZLIB_TREE = "e837057ec4c7607e3c7e1ab2b38ae847ade8cb44"
COMPILER = "f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0"
TARGET = "//examples/zlib/round_trip"
VARIANT = "--define=variant=lean-zip"
CASES = [[], [b""], [b"hello"], [bytes(range(1, 256))], [b"abcd" * 10000],
         [b"z" * 65535], [b"z" * 65536]]


def check_inputs(root, compiler):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

    require(git("rev-parse", "HEAD") == REVISION, "wrong upstream revision")
    require(git("rev-parse", "HEAD:rattle/examples/zlib") == ZLIB_TREE, "wrong Zlib tree")
    require(not git("status", "--porcelain", "--untracked-files=all"), "dirty checkout")
    require(not (root / "user.bazelrc").exists(), "unexpected workspace options")
    require(sha256(compiler) == COMPILER, "wrong compiler")


def exercise(binary):
    with binary.open("rb") as f:
        head = f.read(20)
    require(head[:6] == b"\x7fELF\x02\x01" and head[18:] == b"\x3e\x00", "expected x86-64 ELF")
    results = []
    for args in CASES:
        run = subprocess.run([binary, *args], capture_output=True, check=True, timeout=60)
        require(not run.stdout and not run.stderr, "unexpected output from round_trip")
        results.append({"argument_sizes": list(map(len, args)), "exit": run.returncode})
    return results


def capture(bin_dir, out):
    require(not (bin_dir / "examples/zlib/round_trip/round_trip.verdict.axioms").exists(),
            "conditional verdict")
    files = {}
    for name in ("format", "zip", "round_trip"):
        suffixes = ("theorem", "verdict", "") if name == "round_trip" else ("contracts", "theorem", "typing")
        for suffix in suffixes:
            src = bin_dir / "examples/zlib" / name / (name + ("." + suffix if suffix else ""))
            require(src.stat().st_size, f"empty output {src}")
            shutil.copy2(src, out / src.name)
            files[src.name] = sha256(out / src.name)
    require(files["round_trip"] == files["round_trip.verdict"], "published executable differs from verdict")
    return {"outputs": files, "executions": exercise(out / "round_trip")}


def export(root, out, kernel_root=None):
    check_inputs(root, root / "build/rattle")
    if kernel_root:
        require(not kernel_root.samefile(root), "supply an independent checkout for recheck")
    out.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="zlib-") as base:
        bazel = ["bazel", "--nosystem_rc", "--nohome_rc", f"--output_base={base}"]
        options = ["--lockfile_mode=off", "--define=checked=off", VARIANT]
        build = ["build", "--jobs=1", "--nokeep_going", *options,
                 "//examples/zlib/format", "//examples/zlib/zip", TARGET]
        try:
            subprocess.run(bazel + build, cwd=root, check=True)
            bin_dir = (root / "bazel-bin").resolve(strict=True)
            require(bin_dir.is_relative_to(base), "unexpected Bazel output base")
            report = capture(bin_dir, out)
            report["source"] = source_index(root)
            report["mir"] = export_mir(root, bin_dir, bazel, options, TARGET, out)
            report["proof_objects"] = export_objects(bin_dir, out)
            if kernel_root:
                from replay import recheck
                args = json.loads((out / "verdict.json").read_text())
                report["recheck"] = recheck(kernel_root, bin_dir, args, out, REVISION)
            check_inputs(root, root / "build/rattle")
        finally:
            subprocess.run(bazel + ["shutdown"], cwd=root, check=False)
    report.update(revision=REVISION, zlib_tree=ZLIB_TREE, compiler_sha256=COMPILER,
                  build=build, scope="Upstream x86-64 Rattle verdict and execution samples")
    body = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(f"Captured {len(report['proof_objects'])} AnTT objects, MIR and executable")
    (out / "manifest.json").write_text(body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path, help="upstream/rattle containing build/rattle")
    parser.add_argument("output", type=Path, help="new directory outside the upstream checkout")
    parser.add_argument("--kernel-root", type=Path,
                        help="run upstream two-kernel recheck in a separate pinned rattle/ checkout")
    args = parser.parse_args()
    export(args.workspace.resolve(), args.output.resolve(), args.kernel_root and args.kernel_root.resolve())
