"""Package both observed profiles for all frozen sketches as an IDF test app."""

from pathlib import Path
import hashlib, json, struct, subprocess

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[2] / "build/images"


def append(data, n):
    data.extend(struct.pack("<I", n))


def pack(negative=False, ready=False):
    modes = (2,) if ready else (0, 1)
    paths = [OUT / f"{i:03}" / f"ref{m}" for i in range(1, 101) for m in modes]
    data = bytearray(4 * (1 + len(paths)))
    struct.pack_into("<I", data, 0, len(paths))
    reports = [
        c
        for part in ("dev", "held")
        for row in json.loads((HERE.parent / (part + ".json")).read_text())
        for c in row["cases"]
    ]
    if ready:
        reports = json.loads((HERE.parent / "ready.json").read_text())
    for i, (p, report) in enumerate(zip(paths, reports, strict=True)):
        src = p.with_suffix(".bin").read_bytes()
        frames = p.with_suffix(".frames").read_bytes()
        n, steps = struct.unpack_from("<II", src)
        acts = src[8 : 8 + 8 * n]
        buf = src[8 + 8 * n + 132 :]
        for segment, key in [
            (frames, "trace_sha256"),
            (acts, "translation_sha256"),
            (buf[65536 : 65536 + 4 * n], "code_sha256"),
        ]:
            if hashlib.sha256(segment).hexdigest() != report[key]:
                raise ValueError((p, key))
        if steps != report["steps"] or len(buf) != 524288:
            raise ValueError(p)
        struct.pack_into("<I", data, 4 + 4 * i, len(data) // 4)
        for v in [n, steps]:
            append(data, v)
        data += acts
        for lo, hi in [(65536, 131072), (131072, 524288)]:
            size = (len(buf[lo:hi].rstrip(b"\0")) + 3) // 4
            append(data, 33 + lo // 4)
            append(data, size)
            data += buf[lo : lo + 4 * size]
        # Lossless encoding: previous frame with implicit PC+4, then changes.
        prev = [0] * 32 + [65536]
        for frame in struct.iter_unpack("<33I", frames[:-393216]):
            prev[-1] = (prev[-1] + 4) & 0xFFFFFFFF
            for j, (x, y) in enumerate(zip(prev, frame, strict=True)):
                if x != y:
                    append(data, j)
                    append(data, y)
            append(data, 33)
            prev = list(frame)
        for j, (v,) in enumerate(struct.iter_unpack("<I", frames[-393216:])):
            if v:
                append(data, j)
                append(data, v)
        append(data, 98304)
    # Mutate the first stack pointer immediate, leaving oracle bytes untouched.
    if negative:
        data[4 * (1 + len(paths) + 3)] ^= 1
    Path("bank.bin").write_bytes(data)
    print(len(data), "bytes", hashlib.sha256(data).hexdigest())
    step = (HERE.parent / "Step.rt").read_text()
    lowered = (OUT / "program.rs").read_text()
    needle = "s: &mut [u32]"
    if step not in lowered or step.count(needle) != 1:
        raise ValueError("step mismatch")
    Path("bank.rs").write_text(
        (HERE / "driver.rs").read_text() + step.replace(needle, "s: &mut Memory")
    )
    subprocess.run(
        [
            "rustc",
            "+1.90.0",
            "--edition=2021",
            "--target=riscv32imc-unknown-none-elf",
            "--crate-type=staticlib",
            "-Copt-level=2",
            "-Cpanic=abort",
            "-Coverflow-checks=yes",
            "-Clto=fat",
            "bank.rs",
        ],
        check=True,
    )


if __name__ == "__main__":
    pack()
