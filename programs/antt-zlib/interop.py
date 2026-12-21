"""Exercise the unmodified upstream binary filters with binary data and an independent codec."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import zlib

from export import COMPILER, REVISION, check_inputs, require, sha256
from smoke import graph


def build(root, compiler, out, program):
    crates = graph(root, program)
    stdlib = ",".join(k for k, (p, _) in crates.items() if p.startswith("library/"))
    target = out / program
    inputs = [name + "=" + ",".join([path, *deps]) for name, (path, deps) in crates.items()]
    subprocess.run([compiler, "build", "--unproved", "--threads", "1", "--crate-name", program,
                    "--library-crates", stdlib, "--output", target, *inputs], cwd=root, check=True)
    return target


def filter_bytes(program, data, *args, status=0):
    run = subprocess.run([program, *args], input=data, timeout=60, capture_output=True)
    require(run.returncode == status and not run.stderr, f"{program.name} returned {run.returncode}")
    return run.stdout


def vectors():
    """Fixed regression inputs, including incompressible data and a large repetitive stream."""
    return [
        b"", b"\0", b"A\0B\0C", bytes(range(256)), bytes(range(256)) * 128,
        b"\0" * 65534, b"\0" * 65535, b"\0" * 65536, b"\xff" * 131071,
        hashlib.shake_256(b"rattle2rust/zlib-binary-v1").digest(65537),
    ]


def compare(encoder, decoder, raw):
    sizes = []
    streams = hashlib.sha256()
    for level in range(11):
        encoded = filter_bytes(encoder, raw, str(level))
        require(len(encoded) <= 6 + len(raw) + 5 * (len(raw) // 65535 + 1), "stored_size exceeded")
        require(encoded[:1] == b"\x78", "wrong advertised window")
        other = zlib.decompressobj()
        require(other.decompress(encoded) == raw and other.eof and not other.unused_data,
                "independent decoder disagrees")
        require(filter_bytes(decoder, encoded) == raw, "Rattle round trip failed")
        for invalid in (encoded[:-1], encoded[:-1] + bytes([encoded[-1] ^ 1])):
            require(filter_bytes(decoder, invalid, status=2) == b"", "invalid stream emitted bytes")
        sizes.append(len(encoded))
        streams.update(len(encoded).to_bytes(8, "little"))
        streams.update(encoded)
    for level in range(10):
        require(filter_bytes(decoder, zlib.compress(raw, level)) == raw, "Rattle decoder disagrees")
    return {"bytes": len(raw), "input_sha256": hashlib.sha256(raw).hexdigest(),
            "encoded_sizes": sizes, "streams_sha256": streams.hexdigest()}


def interop(root, compiler):
    check_inputs(root, compiler)
    with tempfile.TemporaryDirectory() as tmp:
        encoder, decoder = (build(root, compiler, Path(tmp), name) for name in ("compress", "decompress"))
        samples = [compare(encoder, decoder, data) for data in vectors()]
        result = {"scope": "unproved binary filter interoperability", "revision": REVISION,
                  "compiler_sha256": COMPILER, "zlib": zlib.ZLIB_RUNTIME_VERSION,
                  "compress_sha256": sha256(encoder), "decompress_sha256": sha256(decoder),
                  "rattle_round_trips": len(samples) * 11, "independent_decodes": len(samples) * 11,
                  "independent_encodes": len(samples) * 10, "invalid_streams": len(samples) * 22,
                  "cases": samples}
    check_inputs(root, compiler)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("compiler", type=Path)
    args = parser.parse_args()
    print(json.dumps(interop(args.workspace.resolve(), args.compiler.resolve()), indent=2))
