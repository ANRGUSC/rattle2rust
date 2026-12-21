"""Offline checker for the pinned Zlib and Bluetooth experiments."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from elftools.elf.elffile import ELFFile

HERE = Path(__file__).resolve().parent
ZLIB = HERE / "antt-zlib"
sys.path[:0] = [str(ZLIB), str(ZLIB / "rv32")]
from evidence import metadata, require, sha256, verdict_args
from export import CASES, COMPILER, REVISION, ZLIB_TREE
import machine

DIGEST = "c133e481ad3002702c8e3da4b24383866bf99efbe8d5ebfdccad37458a816118"


def read(path):
    return json.loads(path.read_bytes())


def host(root):
    m = read(root / "manifest.json")
    require((m["revision"], m["compiler_sha256"], m["zlib_tree"]) ==
            (REVISION, COMPILER, ZLIB_TREE), "unexpected upstream build")
    require(m["executions"] == [dict(argument_sizes=list(map(len, c)), exit=0)
                                for c in CASES], "unexpected execution log")
    for name, digest in m["outputs"].items():
        require(sha256(root / name) == digest, "changed " + name)
    require(m["outputs"]["round_trip"] == m["outputs"]["round_trip.verdict"],
            "verdict differs from published executable")
    args = read(root / "verdict.json")
    verdict_args([dict(mnemonic="RattleVerdict", arguments=args)])
    depth, main = struct.unpack_from("<IQ", (root / "round_trip.mir").read_bytes())
    require(m["mir"] == dict(max_type_depth=depth, main_id=main,
                            sha256=sha256(root / "round_trip.mir"),
                            verdict_args_sha256=sha256(root / "verdict.json")), "MIR drift")
    objects = root / "proofs"
    index = {str(p.relative_to(objects)): metadata(p) for p in objects.rglob("*.oantt")}
    require(len(index) == 74 and index == m["proof_objects"], "object index differs")
    return m


def failure(root, manifest):
    expected = read(machine.HERE / "observed/machine.json")
    for name in ("firmware.rs", "compat.rs"):
        shutil.copyfile(machine.HERE / name, root / name)
    image = machine.load(root)
    src = read(root / "sources.json")
    original = manifest["source"]["sources"]
    shared = sorted(set(src) & set(original))
    require(shared == ["examples/zlib/round_trip/src/main.rt", "examples/zlib/zip/src/lib.rt"]
            and all(src[k] == original[k] for k in shared), "producer source mismatch")
    rows = machine.frames((root / "instructions.log").read_text())
    require(len(rows) == 322, "wrong trace length")
    (root / "Failure.lean").write_text(machine.generate(image, rows))
    with (root / "audit.txt").open("w") as log:
        subprocess.run([os.environ.get("LEAN", "lean"), "-j1", "-s", "65536", "Failure.lean"],
                       cwd=root, stdout=log, check=True, timeout=180)
    for name, digest in expected["sha256"].items():
        require(sha256(root / name) == digest, "failure replay drift in " + name)
    return dict(shared_inputs=shared, loaded=expected["loaded_sha256"],
                steps=len(rows)-1, proofs=expected["proofs"])


def bluetooth(root):
    pair, = (r for r in read(HERE / "ssa/dev-results.json") if r["index"] == 73)
    require(sha256(root / "model.json") == pair["model"], "different Bluetooth model")
    model = read(root / "retry.json")
    for file, key, trace in (("rv32im", "native", "c1"), ("rv32im.isolated", "port", "p1")):
        require(sha256(root / ("rv32im." + trace)) == pair["rv32im"]["results"][1]["trace"],
                "different startup observations")
        code = bytearray()
        with (root / file).open("rb") as handle:
            elf = ELFFile(handle)
            for name in (".cpp", ".translated", ".text"):
                section = elf.get_section_by_name(name)
                require(section["sh_addr"] == 65536 + len(code), "noncontiguous text")
                data = section.data()
                if key == "port" and name == ".cpp":
                    require(not any(data), "C++ remains in isolated image")
                else:
                    require(hashlib.sha256(data).hexdigest() == pair["rv32im"]["text"][name],
                            "different Bluetooth code section")
                code.extend(data)
            require(code == b"".join(struct.pack("<I", n) for n in model[key]["text"]),
                    "model does not contain the loaded instruction words")
    # Build a separate project with a fresh module path. Never import a shipped olean.
    work = root.parent / "scratch"
    for name in ("Compile.lean", "Exec.lean", "io/Agreement.lean", "io/RV.lean",
                 "image/Image.lean", "ssa/replay-retry.sh",
                 *(str(f.relative_to(HERE)) for f in (HERE / "ssa").glob("Retry*.lean"))):
        dest = work / "programs" / name
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(HERE / name, dest)
    material = work / "build/ssa/073"
    material.mkdir(parents=True)
    shutil.copyfile(root / "retry.json", material / "retry.json")
    subprocess.run(["bash", "programs/ssa/replay-retry.sh", "--require-model"], cwd=work,
                   check=True, stdout=sys.stderr, timeout=600)
    return dict(model=sha256(material / "retry.json"), paired_texts=True,
                native_evaluation=True, scope="Both setup waits under modeled service replies")


def replay(path):
    with TemporaryDirectory() as temp, path.open("rb") as handle:
        root = Path(temp)
        require(hashlib.file_digest(handle, "sha256").hexdigest() == DIGEST, "different archive")
        with ZipFile(handle) as z:
            z.extractall(root)
        m = host(root / "host")
        return dict(schema="rattle2rust.applications/1", archive=DIGEST,
                    upstream=m["revision"], producer_proof_objects=len(m["proof_objects"]),
                    verdict=m["outputs"]["round_trip.verdict"], compiler_rerun=False,
                    zlib=failure(root / "c3", m), bluetooth=bluetooth(root / "bluetooth"),
                    physical=False, whole_codec_refinement=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    print(json.dumps(replay(parser.parse_args().archive), indent=2))
