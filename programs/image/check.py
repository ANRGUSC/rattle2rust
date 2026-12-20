"""Collect per-instruction oracle states from the original RV32 ELF under QEMU."""

from translate import *
import resource, tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def limit():
    resource.setrlimit(resource.RLIMIT_FSIZE, (64000000, 64000000))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def reference(path, stop):
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        log = Path(tmp) / "cpu"
        run = subprocess.run(
            ["qemu-riscv32", "-one-insn-per-tb", "-d", "cpu,nochain", "-D", log, path],
            capture_output=True,
            timeout=15,
            preexec_fn=limit,
        )
        if run.returncode or len(run.stdout) != 0x60000:
            raise ValueError((path, run.returncode, len(run.stdout)))
        dump = log.read_bytes()
    values = [int(x, 16) for x in re.findall(rb" ([0-9a-f]{8})(?=\s)", dump)]
    if len(values) % 33 or values[0] != 65536:
        raise ValueError(path)
    frames = bytearray()
    pcs = set()
    for j in range(33, len(values), 33):
        pc = values[j]
        pcs.add(values[j - 33])
        frames += struct.pack("<33I", *values[j + 1 : j + 33], pc)
        if pc == stop:
            break
    else:
        raise ValueError("missing stop")
    return bytes(frames) + run.stdout, pcs, j // 33, values[j + 4]


def run(path):
    pairs, mem, start, end, stop = translate(path)
    expected, pcs, n, gp = reference(path, stop)
    # The first boot instruction overwrites the process-specific Linux SP.
    data = (
        struct.pack("<II", len(pairs), n)
        + b"".join(struct.pack("<II", a, b) for _, a, b in pairs)
        + bytes(128)
        + struct.pack("<I", 65536)
        + mem
    )
    for target in ("rv32im", "rv32imc"):
        p = subprocess.run(
            ["qemu-riscv32", OUT / target], input=data, capture_output=True, timeout=20
        )
        if p.returncode or p.stdout != expected:
            k = next(
                (i for i, (a, b) in enumerate(zip(p.stdout, expected)) if a != b),
                min(len(p.stdout), len(expected)),
            )
            raise ValueError(
                (
                    path,
                    target,
                    p.returncode,
                    k // 132,
                    k % 132 // 4,
                    expected[k : k + 4].hex(),
                    p.stdout[k : k + 4].hex(),
                )
            )
    path.with_suffix(".bin").write_bytes(data)
    path.with_suffix(".frames").write_bytes(expected)
    path.with_suffix(".json").write_text(json.dumps(pairs, separators=(",", ":")))
    return dict(
        profile=int(path.name[-1]),
        code_sha256=sha(mem[65536:stop]),
        translation_sha256=sha(data[8 : 8 + 8 * len(pairs)]),
        steps=n,
        visited=sorted((pc - start) // 4 for pc in pcs if start <= pc < end),
        sketch_words=(end - start) // 4,
        trace_sha256=sha(expected),
        exit={0: "budget", 0xFFFFFFFF: "returned", 0xFFFFFFFE: "nonreturning import"}[
            gp
        ],
    )


def study(which):
    result = []
    for i in select(which):
        d = OUT / f"{i:03}"
        row = ROWS[i - 1]
        cases = [run(d / f"ref{m}") for m in (0, 1)]
        words = cases[0]["sketch_words"]
        seen = len(set().union(*(set(c.pop("visited")) for c in cases)))
        result.append(
            dict(
                index=i,
                source=row["path"],
                blob=row["blob"],
                chip=(d / "profile").read_text(),
                extra=(d / "virtual.h").read_text().strip().splitlines(),
                imports=len(json.loads((d / "imports.json").read_text())),
                words=words,
                visited=seen,
                cases=cases,
            )
        )
        print(i, seen, words, [(c["steps"], c["exit"]) for c in cases], flush=True)
    (OUT / (which + ".json")).write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    study(sys.argv[1])
