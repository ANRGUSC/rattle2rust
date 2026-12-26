"""Export the pinned Rattle compiler's packed MIR for the corpus sources.

Five source modules compile unchanged. The buffers module is rejected because
of one declaration (app_free), so the byte-preserving campaign 7 diagnostic
split supplies the MIR of its other functions; app_free itself has no MIR.

    export.py write DIR --rattle-root R   store NAME.rtb.hex + modules.json
    export.py check DIR --rattle-root R   rebuild and compare every byte
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "frontends/campaign6-mir"))
sys.path.insert(0, str(ROOT / "contracts/campaign7-mir-evaluation"))

ROSTER = ROOT / "contracts/campaign6-evaluation/roster.json"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def layouts():
    """(name, original path, exact bytes handed to the compiler)."""
    from diagnose_buffers import FREE
    for relative, digest in sorted(json.loads(ROSTER.read_text())["source_sha256"].items()):
        data = (ROOT / relative).read_bytes()
        assert sha(data) == digest, "source drift: " + relative
        stem = Path(relative).stem
        if stem == "buffers":
            assert data.count(FREE) == 1
            yield "buffers-remaining", relative, data.replace(FREE, b"", 1)
            yield "buffers-free-only", relative, FREE
        else:
            yield stem, relative, data


def compile_all(root):
    from build_interfaces import build_interfaces, COMPILER_SHA
    from extract import PIN
    from rattlec.mir import stages
    binary = build_interfaces(root)
    record, blobs = {"compiler_sha256": COMPILER_SHA, "upstream_pin": PIN, "modules": {}}, {}
    for name, relative, data in layouts():
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            source = work / "source.rt"
            source.write_bytes(data)
            p = subprocess.run(stages(root, binary, source, work)[0], cwd=root, timeout=120,
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            row = {"source": relative, "compiled_sha256": sha(data), "exit": p.returncode}
            if p.returncode == 0:
                blobs[name] = (work / "crate.rtb").read_bytes()
                row["artifact_sha256"] = sha(blobs[name])
            record["modules"][name] = row
            print(name, row, p.stdout[-400:] if p.returncode else "", flush=True)
    return record, blobs, library_text(library_scalars(root, binary))


def scalar(ty):
    return ty["kind"] == "Bool" or ty["kind"] == "Int" and ty["args"][0]["kind"] in ("U32", "I32")


def functions_of(data):
    """The function list of a bodies file, checksums checked.

    Core's later declaration list has type constants that the pinned decoder
    does not read, so this stops after the functions, which come first."""
    from rattlec.mir_codec import COMPILER, Reader
    header = b"rattle " + COMPILER.encode() + b" bodies\n"
    assert data.startswith(header), "not a bodies file of the pinned compiler"
    file = Reader(data, len(header))
    file.sub(file.number(8), checked=True)
    file.sub(12, checked=True)
    total = Reader(data, len(data) - 12).sub(12, checked=True).number()
    body = file.sub(file.end - file.pos - total - 24, checked=True)
    return body.many(body.defined)


def library_scalars(root, binary):
    """Every non-generic function body over u32, i32 and bool of upstream's own core crate.

    The corpus calls methods such as u32::min by item id only; their bodies are
    in core's bodies file, produced here by the same pinned compiler."""
    from build_interfaces import LIBS
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp) / "core.rtb"
        subprocess.run([binary, "bodies", "--library-crates", ",".join(LIBS), "--crate-name", "core",
                        "--output", out, root / "library/core/src/lib.rt"],
                       cwd=root, check=True, timeout=600)
        data = out.read_bytes()
    print("core.rtb", len(data), sha(data), flush=True)
    functions = [f for f in functions_of(data) if f["has_body"]
                 and f["generics"]["parameter_count"] == 0 and scalar(f["result"])
                 and f["parameters"] and all(map(scalar, f["parameters"]))]
    print("32-bit scalar core bodies", len(functions), flush=True)
    return {"crate": "core", "bodies_sha256": sha(data), "bodies_bytes": len(data),
            "functions": sorted(functions, key=lambda f: f["name"] + f["id"])}


def library_text(library):
    rows = ",\n".join(json.dumps(f, sort_keys=True, separators=(",", ":")) for f in library["functions"])
    head = {k: v for k, v in library.items() if k != "functions"}
    return json.dumps(head, sort_keys=True)[:-1] + ', "functions": [\n' + rows + "\n]}\n"


def text(blob):
    h = blob.hex()
    return "\n".join(h[i:i + 120] for i in range(0, len(h), 120)) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["write", "check"])
    p.add_argument("dir", type=Path)
    p.add_argument("--rattle-root", type=Path, required=True)
    a = p.parse_args()
    record, blobs, library = compile_all(a.rattle_root.resolve())
    if a.mode == "write":
        a.dir.mkdir(parents=True, exist_ok=True)
        (a.dir / "modules.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        (a.dir / "core-scalars.json").write_text(library)
        for name, blob in blobs.items():
            (a.dir / (name + ".rtb.hex")).write_text(text(blob))
        return
    assert json.loads((a.dir / "modules.json").read_text()) == record, "module record differs"
    assert (a.dir / "core-scalars.json").read_text() == library, "library bodies differ"
    assert {f.name for f in a.dir.glob("*.rtb.hex")} == {n + ".rtb.hex" for n in blobs}
    for name, blob in blobs.items():
        assert bytes.fromhex((a.dir / (name + ".rtb.hex")).read_text()) == blob, "bytes differ: " + name
    print("fresh compiler output equals all stored snapshots")


if __name__ == "__main__":
    main()
