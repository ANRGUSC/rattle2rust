"""Build and capture upstream's checked Zlib application in a fresh Bazel output base."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


REVISION = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
ZLIB_TREE = "e837057ec4c7607e3c7e1ab2b38ae847ade8cb44"
COMPILER = "f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0"
TARGET = "//examples/zlib/round_trip"
VARIANT = "--define=variant=lean-zip"
CASES = [[], [b""], [b"hello"], [bytes(range(1, 256))], [b"abcd" * 10000],
         [b"z" * 65535], [b"z" * 65536]]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha256(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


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


def export(root, out):
    check_inputs(root, root / "build/rattle")
    out.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="zlib-") as base:
        bazel = ["bazel", "--nosystem_rc", "--nohome_rc", f"--output_base={base}"]
        build = ["build", "--jobs=1", "--nokeep_going", "--lockfile_mode=off", VARIANT,
                 "//examples/zlib/format", "//examples/zlib/zip", TARGET]
        try:
            subprocess.run(bazel + build, cwd=root, check=True)
            bin_dir = (root / "bazel-bin").resolve(strict=True)
            report = capture(bin_dir, out)
            check_inputs(root, root / "build/rattle")
        finally:
            subprocess.run(bazel + ["shutdown"], cwd=root, check=False)
    report.update(revision=REVISION, zlib_tree=ZLIB_TREE, compiler_sha256=COMPILER,
                  build=build, scope="Upstream x86-64 Rattle verdict and execution samples")
    body = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(body)
    (out / "manifest.json").write_text(body)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path, help="upstream/rattle containing build/rattle")
    parser.add_argument("output", type=Path, help="new directory outside the upstream checkout")
    args = parser.parse_args()
    export(args.workspace.resolve(), args.output.resolve())
