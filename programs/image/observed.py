"""Generate Lean propositions for exact QEMU snapshots, without digest equality as a premise."""

from collect import *
import struct


def sparse(data):
    return [[i, v] for i, (v,) in enumerate(struct.iter_unpack("<I", data)) if v]


def generate(i, mode):
    d = OUT / f"{i:03}"
    p = d / f"ref{mode}"
    code = json.loads(p.with_suffix(".json").read_bytes())
    src = p.with_suffix(".bin").read_bytes()
    frames = p.with_suffix(".frames").read_bytes()
    obj = dict(
        code=code,
        initial=sparse(src[8 + 8 * len(code) + 132 :]),
        frames=list(struct.iter_unpack("<33I", frames[:-393216])),
        finalRAM=sparse(frames[-393216:]),
    )
    evidence = json.dumps(obj, separators=(",", ":")).encode()
    p.with_suffix(".observed").write_bytes(evidence)
    return hashlib.sha256(evidence).hexdigest()


def certify(indices, modes=(0, 1)):
    code = [
        "import Observed",
        "open Image",
        "set_option maxRecDepth 2048",
        'private def prog := include_str "step.json"',
    ]
    rows = []
    for i in indices:
        for m in modes:
            digest = generate(i, m)
            rows.append([i, m, digest])
            key = f"p{i}_{m}"
            code.extend(
                [
                    f'private def {key} := include_str "{i:03}/ref{m}.observed"',
                    f"theorem proof_{key} : checks prog {key} = true := by native_decide",
                    f"def agreement_{key} := both prog {key} proof_{key}",
                    f"#print axioms agreement_{key}",
                ]
            )
    path = OUT / f"Proof{indices[0]}.lean"
    path.write_text("\n".join(code) + "\n")
    subprocess.run(["lean", "-s", "65536", path], check=True)
    return rows


if __name__ == "__main__":
    mode = sys.argv[1]
    ids = select("all" if mode == "ready" else mode)
    with cf.ThreadPoolExecutor(4) as pool:
        groups = list(
            pool.map(
                lambda xs: certify(xs, (2,) if mode == "ready" else (0, 1)),
                [ids[i : i + 5] for i in range(0, len(ids), 5)],
            )
        )
    summary = dict(
        step=hashlib.sha256((OUT / "step.json").read_bytes()).hexdigest(),
        evidence=sum(groups, []),
    )
    (OUT / (sys.argv[1] + "-observed.json")).write_text(
        json.dumps(summary, indent=1) + "\n"
    )
