"""Recheck frozen sketch 3 at source level, optionally against the RV32 pair."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from lower import translate

MANIFEST = "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76"
ADAPTER = "47f0060116ed7a483ed241c44931da4a828b64ec429afe65c110e32d49529e29"
PORT = "37700e7a47b3743fc2bf486f3643cc62f468e8e4ef4063bc93ddd2bb1b734b19"
LIFT = "55911261430e9fc46d16343d4c14ce18220a69b841c1148f548145a2646930db"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, label):
    if not ok:
        raise ValueError(label)


def prepare(work, source):
    manifest = (ROOT / "programs/frozen.json").read_bytes()
    require(sha(manifest) == MANIFEST, "frozen manifest changed")
    row = json.loads(manifest)["programs"][2]
    if source is None:
        source = Path(os.environ["ARDUINO_CORE"]) / row["path"]
    data = source.read_bytes()
    blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    require(blob == row["blob"], "wrong Arduino source")
    adapter = (HERE.parent / "device.cpp").read_bytes()
    require(sha(adapter) == ADAPTER, "changed C++ adapter")
    (work / "source.ino").write_bytes(data)
    (work / "device.cpp").write_bytes(adapter)
    src = subprocess.check_output(["g++", "-E", "-P", "-nostdinc", "-DHIGH=1", "-DLOW=0",
                                   "-x", "c++", "source.ino"], cwd=work)
    (work / "input.cpp").write_bytes(src)
    rt = (HERE.parent / "RMT_EndOfTransmissionState.rt").read_bytes()
    require(sha(rt) == PORT and translate(src.decode()).encode() == rt, "Rattle mismatch")
    (work / "program.rt").write_bytes(rt)
    history = json.loads((HERE.parent / "results.json").read_bytes())[0]
    require(history["index"] == 3 and history["lifted"] == LIFT and history["port"] == PORT,
            "unexpected archive row")
    return dict(manifest=MANIFEST, original=blob, cpp=sha(src), adapter=ADAPTER, port=PORT)


def compare(work):
    for file in ("probe.cpp", "probe.rs"):
        shutil.copyfile(HERE / file, work / file)
    subprocess.run(["g++", "-std=c++17", "-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                    "probe.cpp", "-o", "cpp"], cwd=work, check=True)
    rustc = os.environ.get("RUSTC", "rustc")
    rust = [rustc, "--edition", "2021", "-O", "probe.rs", "-o", "port"]
    subprocess.run(rust, cwd=work, check=True)
    words = [0, 1, 2, 256, 0x80000000, 0xffffffff]
    cases = list(itertools.product(words, repeat=3))
    raw = "".join(f"{a} {b} {c}\n" for a, b, c in cases).encode()

    def observe(path):
        return subprocess.check_output([path], input=raw, cwd=work, timeout=30)

    reference = observe("./cpp")
    require(reference == observe("./port"), "different C++ and Rattle traces")
    runs = reference.split(b"RETURN\n")
    require(len(runs) == len(cases)+1 and not runs[-1], "incomplete runs")
    for (init, _, final), part in zip(cases, runs[:-1], strict=True):
        require(len(part.splitlines()) == 31 + (init == 0) + (final == 0), "missing branch")
    (work / "host.trace").write_bytes(reference)

    # A low-byte test incorrectly treats a nonzero word such as 256 as failure.
    bad = work / "bad"
    bad.mkdir()
    shutil.copyfile(work / "probe.rs", bad / "probe.rs")
    code = (work / "program.rt").read_text()
    wrong = code.replace("if io(970,2,400000) == 0", "if (io(970,2,400000) & 255) == 0")
    (bad / "program.rt").write_text(wrong)
    subprocess.run(rust, cwd=bad, check=True)
    altered = observe("./bad/port").split(b"RETURN\n")
    require(len(altered) == len(runs) and all(
        (runs[i] != altered[i]) == (a != 0 and (a & 255) == 0)
        for i, (a, _, _) in enumerate(cases)), "unexpected low-byte mutant behavior")
    return dict(cases=len(cases), calls=sum(len(x.splitlines()) for x in runs),
                trace_sha256=sha(reference), altered=sum(x != y for x,y in zip(runs, altered)))


def lean(work, binary):
    goals = {
        "EOT": {"exactCpp", "exactPort", "actions", "counts"},
        "Wide": {"failures", "quotient", "histories", "sound", "everyPrefix"},
        "Controls": {"controls", "schedule"}
    }
    path = str(work)
    if binary:
        blob = binary.read_bytes()
        require(sha(blob) == LIFT, "unexpected RV32 pair digest")
        (work / "binary.json").write_bytes(blob)
        path += os.pathsep + str(ROOT / "build/io")
        goals["Binary"] = {"linked"}
    report = {}
    for module, expected in goals.items():
        src = module + ".lean"
        shutil.copyfile(HERE / src, work / src)
        proc = subprocess.run([os.environ.get("LEAN", "lean"), "-j1", "-s", "65536",
                               "-o", module+".olean", "./"+src], cwd=work, text=True,
                              env={**os.environ, "LEAN_PATH": path},
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (work / (module+".audit")).write_text(proc.stdout)
        require(proc.returncode == 0, proc.stdout)
        matches = re.findall(
            r"'EOT\.(\w+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            proc.stdout)
        require(len(matches) == len(expected) and {n for n,_ in matches} == expected, module)
        for name, text in matches:
            deps = sorted(x.strip() for x in text.split(",") if x.strip())
            if module != "Binary":
                require(set(deps) <= {"propext", "Classical.choice", "Quot.sound"}, name)
            require("sorryAx" not in deps, name)
            report[name] = deps
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="unchanged original .ino, or set ARDUINO_CORE")
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    parser.add_argument("--binary", type=Path, help="also require exact binary.json and build/io")
    args = parser.parse_args()
    target = args.out.resolve()
    target.mkdir(parents=True)
    inputs = prepare(target, args.source)
    host = compare(target)
    audits = lean(target, args.binary)
    result = dict(index=3, inputs=inputs, host=host, axioms=audits,
                  linked_digest=LIFT if args.binary else None,
                  raw_register_replies_proved=False, hardware_attested=False)
    (target / "eot.json").write_text(json.dumps(result, indent=2) + "\n")
    print("Host runs", host, "audits", len(audits), "linked replay", bool(args.binary))
