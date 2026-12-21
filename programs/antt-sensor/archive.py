"""Replay the private evidence archive against the reviewed checkout."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from combine import combine
from offline import replay
from receipt import HERE, require

ARCHIVE = "0639e809be922ae53d5bfad4ef89ef688274737604a32c976b78b3ed00ede7fa"


def restore(path, root):
    with path.open("rb") as handle:
        require(sha256(handle.read()).hexdigest() == ARCHIVE, "unexpected archive digest")
        with ZipFile(handle) as z:
            for key, record in json.loads(z.read("index.json")).items():
                dest = (root / key).resolve()
                require(dest.is_relative_to(root), "invalid output")
                if "repo" in record:
                    source = (HERE.parent / record["repo"]).resolve()
                    require(source.is_relative_to(HERE.parent), "invalid checkout input")
                    data = source.read_bytes()
                else:
                    data = z.read(record["blob"])
                    require(sha256(data).hexdigest() == record["blob"], "damaged input")
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as f:
                    f.write(data)


def controls(root):
    """Change one input at a time. Only a specific failure counts as rejection."""
    machine = root / "machine"
    producer = root / "production/producer"
    outcomes = {}

    def test(name, path, change, expected):
        original = path.read_bytes()
        candidate = change(original)
        require(original != candidate, "ineffective control " + name)
        path.write_bytes(candidate)
        try:
            combine(producer, machine)
        except ValueError as exc:
            require(str(exc) == expected, f"{name} failed for the wrong reason: {exc}")
            outcomes[name] = expected
        else:
            raise ValueError("mutation survived " + name)
        finally:
            path.write_bytes(original)

    test("changed_channel", producer / "original/lib.rt",
         lambda b: b.replace(b"left.wrapping_add(right)", b"left.wrapping_add(left)"),
         "source mismatch original")
    test("wrong_theorem", producer.parent / "sample_integrator.theorem",
         lambda b: b[:-1], "different upstream proof file theorem")
    test("swapped_image", machine / "firmware.elf",
         lambda _: (machine / "relocated/firmware.elf").read_bytes(), "unexpected ELF digest")
    test("changed_image", machine / "relocated/firmware.elf",
         lambda b: b[:-1] + bytes([b[-1] ^ 1]), "wrong image")
    test("dropped_byte", machine / "firmware.uart", lambda b: b[:-1], "unexpected QEMU UART")
    test("different_trace", machine / "firmware.trace", lambda b: b + b"X", "stale C3 receipt")
    return outcomes


def verify_archive(path, inspect_build=None):
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        restore(path, root)
        machine = root / "machine"
        record = combine(root / "production/producer", machine)
        require(record == json.loads((HERE / "observed/combined.json").read_bytes()),
                "different combined evidence")
        rejected = controls(root)
        rejected["detached_proof"] = replay(machine, inspect_build)
        require(record == combine(root / "production/producer", machine),
                "unexpected side effect during verification")
        return dict(schema="rattle2rust.sensor.replay/1", archive_sha256=ARCHIVE,
                    shared_source=record["shared_source"], compiler_proof_identity=True,
                    compiler_rerun=False, physical=False, rejected=rejected,
                    layouts=[dict(elf=x["elf"], loaded=x["loaded"],
                                  transitions=x["transitions"], mutant_transitions=x["mutant"],
                                  proofs=len(x["proofs"]))
                             for x in record["layouts"]], scope=record["scope"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", action="version", version="sensor-replay 1.0")
    parser.add_argument("--json", action="store_true", help="emit the v1 verification report")
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    with redirect_stdout(sys.stderr):
        report = verify_archive(args.archive)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print("Original proof objects and both machine proofs match the recorded source.")
        for name, reason in report["rejected"].items():
            print(f"Rejected {name}: {reason}")
