"""Build a reproducible receipt from the original Rattle compiler, or audit one offline.

The direct compiler path checks the frontend. --checked also requires the upstream
Bazel proof outputs. Offline verification checks identity and consistency only.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


REVISION = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
COMPILER = "f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0"
CRATE = "sample_integrator"
PACKAGE = Path("examples") / CRATE
SOURCES = {
    "src/lib.rt": "7717a2575263173f63bf72ba2a6faa278bef7dbb4e891b5d9efcabe3add8afa5",
    "proofs/Lib.antt": "24e82b583806c68ea74ac941ecfc520565b0177c4fa8bf7edc2d8073eaa7659f",
    "BUILD.bazel": "cbbec201badeb89dc08f40c0c7781ff09a6487bce37f05f6ab844b4f33d78c64",
}
CORE = {
    "rti": "92d491b809f5edd1659909b0862469c425d34cd38e239e80346180b1e60fb72f",
    "rtc": "8b9f12f552273e20905a72d6a8b59c8858a3cc97ea36010cb239e3426e61c99b",
    "rtm": "9aa8bf9edc0085b64f2694d035e21902879081628621d0736dbd087ccd80121f",
}
ORIGINAL = {
    "rti": "e0995fad3eb23eefd14265c3f42a79add6e532d6825aac04036fabad350094d2",
    "rtc": "cbdcd3fe629d14927ad27edfa5f43ed2c7f3513863246c75a3efd679bee57562",
    "rtb": "04388a7f1e88e89cfd3494a8bd10bbc1584a1e4ac7379c1b1cdfa00e383502d1",
    "rtg": "694971727c88eb6df896c01619e2e2846d0d564c17ea539d3cd0fc1f763ec101",
    "rtm": "34b00b5e00eb6559a1ef279fcb2c3febdd4ce368b7099598ff7dece0b6d0625c",
}
CHANGED = {
    **ORIGINAL,
    "rtb": "dbb5cf547afcd25a42ef6384601aa3093747913f2dbfdd0e1898bebd3bcc592c",
    "rtm": "00405be3cc4591b9a2156edc6e00b940dcbbd7adefcfa72d9acfde4a1d8e25cc",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    require(path.is_file() and not path.is_symlink(), f"missing or linked input: {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_cases(sensor):
    for file, want in SOURCES.items():
        require(digest(sensor / file) == want, f"changed sensor {file}")
    text = (sensor / "src/lib.rt").read_text()
    return {
        "original": text,
        "changed_operator": text.replace("wrapping_mul", "wrapping_add"),
        "stronger_precondition": text.replace("ensures", "requires { count ≡ 0 }\n    ensures", 1),
        "changed_postcondition": text.replace(" * count", " + count", 1),
    }


def calls(core, main):
    """Find exact named core records and their references only in the pinned MIR pair."""
    found = []
    for operation in ("wrapping_add", "wrapping_mul"):
        full = "core::num::unsigned::arithmetic::impl-u32::" + operation
        marker = bytes([len(full)]) + full.encode()
        require(core.count(marker) == 1, f"missing or repeated definition {full}")
        position = core.index(marker) - 8
        item = core[position:position + 8]
        for ref in re.finditer(re.escape(item), main):
            found.append({"name": full, "id_le": item.hex(), "core_offset": position,
                          "call_offset": ref.start()})
    return sorted(found, key=lambda row: row["call_offset"])


def source_ranges(text):
    rows = {}
    lines = text.splitlines(keepends=True)
    for name, first in (("weighted", 1), ("advance", 8)):
        body = "".join(lines[first - 1:first + 5])
        start = len("".join(lines[:first - 1]).encode())
        rows[name] = {"line": first, "end_line": first + 5, "start_byte": start,
                      "end_byte_exclusive": start + len(body.encode()), "source": body,
                      "contract_line": first + 2, "body_line": first + 4, "requires": []}
    return rows


def compile_all(root, compiler, out, cases):
    def run(step, name, ext, directory, args, source):
        output = directory / (name + "." + ext)
        subprocess.run([compiler, step, "--threads", "1", "--crate-name", name,
                        "--output", output, *args, source], cwd=root, check=True)

    core = "library/core/src/lib.rt"
    library = ["--library-crates", "core"]
    run("interface", "core", "rti", out, [*library, "--codegen-output", out / "core.rtc"], core)
    run("mir", "core", "rtm", out, library, core)
    imports = ["--interface", out / "core.rti", "--codegen-interface", out / "core.rtc"]
    for case, text in cases.items():
        folder = out / case
        folder.mkdir()
        lib = folder / "lib.rt"
        lib.write_text(text)
        run("interface", CRATE, "rti", folder,
            [*imports, "--codegen-output", folder / (CRATE + ".rtc")], lib)
        run("bodies", CRATE, "rtb", folder,
            [*imports, "--export-output", folder / (CRATE + ".rtg")], lib)
        run("mir", CRATE, "rtm", folder, imports, lib)


def checked_files(root, out):
    """Copy only the sensor's artifacts, leaving the Bazel dependency tree in place."""
    pkg = root / PACKAGE
    source_cases(pkg)
    built = root / "bazel-bin" / PACKAGE
    for ext in ("rti", "rtc", "rtb", "rtg"):
        name = CRATE + "." + ext
        require((built / name).read_bytes() == (out / "original" / name).read_bytes(),
                f"Bazel and direct compilation disagree on {name}")
    proof = out / "checked"
    proof.mkdir()
    for step in ("contracts", "theorem", "typing"):
        name = CRATE + "." + step
        shutil.copyfile(built / name, proof / name)
        cache = built / (name + ".cache")
        for file in sorted(cache.rglob("*.oantt")):
            if file.name.startswith("Rattle-" + CRATE + "-"):
                dst = proof / file.relative_to(built)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(file, dst)


def proof_receipt(out):
    proof = out / "checked"
    result = {"steps": {}, "objects": {}}
    for step in ("contracts", "theorem", "typing"):
        file = proof / (CRATE + "." + step)
        require(file.read_bytes().startswith(b"rattle 178810e5606b0129 proof\n"), "wrong proof file")
        result["steps"][step] = digest(file)
    for file in sorted(proof.rglob("*.oantt")):
        fields, imports = {}, []
        with file.open("rb") as stream:
            while "body" not in fields:
                line = stream.readline()
                require(line.startswith(b"--@ ") and line.endswith(b"\n"), "invalid AnTT header")
                key, _, val = line[4:-1].partition(b" ")
                if key == b"import":
                    imports.append(val.split(b" ", 1)[0].decode())
                elif key in (b"module", b"antt-checked", b"holes", b"items", b"body", b"skipped", b"refused"):
                    require(key.decode() not in fields, "duplicate AnTT field")
                    fields[key.decode()] = val.decode()
            require(file.stat().st_size == stream.tell() + int(fields["body"]), "truncated object")
        require(fields["antt-checked"] == "98" and fields["holes"] == "[]"
                and not {"skipped", "refused"}.intersection(fields), "unfinished AnTT module")
        result["objects"][str(file.relative_to(proof))] = {
            "module": fields["module"], "items": int(fields["items"]),
            "imports": sorted(imports), "sha256": digest(file),
        }
    for suffix in ("contracts", "crate-src", "crate-needs"):
        family = "Rattle-" + CRATE + "-" + suffix
        require(any(row["module"].startswith(family) and row["items"] > 0
                    for row in result["objects"].values()), f"missing {family}")
    return result


def receipt(sensor, out, checked):
    cases = source_cases(sensor)
    for ext, want in CORE.items():
        require(digest(out / ("core." + ext)) == want, f"unexpected core {ext}")
    core = (out / "core.rtm").read_bytes()
    runs = {}
    for case, source in cases.items():
        folder = out / case
        require((folder / "lib.rt").read_bytes() == source.encode(), "source mismatch " + case)
        expected = CHANGED if case == "changed_operator" else ORIGINAL
        for ext, want in expected.items():
            require(digest(folder / (CRATE + "." + ext)) == want, f"{case}: unexpected {ext}")
        refs = calls(core, (folder / (CRATE + ".rtm")).read_bytes())
        require([r["call_offset"] for r in refs] == [141, 162, 260], "MIR call sites changed")
        expected_middle = "wrapping_add" if case == "changed_operator" else "wrapping_mul"
        require([r["name"].split("::")[-1] for r in refs] ==
                ["wrapping_add", expected_middle, "wrapping_add"], "wrong arithmetic")
        runs[case] = {"source": digest(folder / "lib.rt"), "outputs": expected, "calls": refs}
    report = {"schema": 1, "upstream": REVISION, "compiler": COMPILER, "inputs": SOURCES,
              "core": CORE, "functions": source_ranges(cases["original"]), "runs": runs,
              "scope": "upstream frontend and source controls"}
    if checked:
        report["checked"] = proof_receipt(out)
        report["scope"] += " with upstream Bazel proof artifacts"
    return report


def verify(sensor, out, checked=False):
    recorded = json.loads((out / "producer.json").read_text())
    require(not checked or "checked" in recorded, "missing requested proof artifacts")
    require(recorded == receipt(sensor, out, "checked" in recorded), "inconsistent producer receipt")
    return recorded


def build(sensor, root, compiler, out, checked=False):
    cases = source_cases(sensor)
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip() == REVISION,
            "wrong upstream revision")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "."], cwd=root, check=True)
    require(digest(compiler) == COMPILER, "wrong Rattle compiler")
    out.mkdir(parents=True, exist_ok=False)
    compile_all(root, compiler, out, cases)
    if checked:
        checked_files(root, out)
    report = receipt(sensor, out, checked)
    (out / "producer.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    return verify(sensor, out, checked)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sensor", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--workspace", type=Path, default=os.getenv("RATTLE_WORKSPACE"))
    parser.add_argument("--compiler", type=Path)
    parser.add_argument("--checked", action="store_true")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--verify", type=Path)
    ns = parser.parse_args()
    if ns.verify:
        result = verify(ns.sensor, ns.verify, ns.checked)
    else:
        if not ns.workspace:
            parser.error("provide --workspace or RATTLE_WORKSPACE")
        base = ns.workspace.resolve()
        binary = (ns.compiler or base / "build/rattle").resolve()
        result = build(ns.sensor, base, binary, ns.out.resolve(), ns.checked)
    print(result["scope"])
