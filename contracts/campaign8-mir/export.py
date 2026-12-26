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
    return record, blobs


def text(blob):
    h = blob.hex()
    return "\n".join(h[i:i + 120] for i in range(0, len(h), 120)) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["write", "check"])
    p.add_argument("dir", type=Path)
    p.add_argument("--rattle-root", type=Path, required=True)
    a = p.parse_args()
    record, blobs = compile_all(a.rattle_root.resolve())
    if a.mode == "write":
        a.dir.mkdir(parents=True, exist_ok=True)
        (a.dir / "modules.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        for name, blob in blobs.items():
            (a.dir / (name + ".rtb.hex")).write_text(text(blob))
        return
    assert json.loads((a.dir / "modules.json").read_text()) == record, "module record differs"
    assert {f.name for f in a.dir.glob("*.rtb.hex")} == {n + ".rtb.hex" for n in blobs}
    for name, blob in blobs.items():
        assert bytes.fromhex((a.dir / (name + ".rtb.hex")).read_text()) == blob, "bytes differ: " + name
    print("fresh compiler output equals all stored snapshots")


if __name__ == "__main__":
    main()
