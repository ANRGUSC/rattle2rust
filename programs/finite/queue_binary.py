from pathlib import Path
import sys, subprocess, json, hashlib
from pairs import HERE, OUT, read_image, changed, paths, sat, z

sys.path.insert(0, str(HERE.parents[1]))
from r2r.program import compile_program


def build(sdk):
    d = OUT / "Queue"
    d.mkdir(exist_ok=True, parents=True)
    row = json.loads((HERE.parent / "frozen.json").read_bytes())["programs"][22]
    data = (sdk / row["path"]).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != row["blob"]:
        raise ValueError("Queue source")
    (d / "source.ino").write_bytes(data)
    compile_program((HERE.parent / "apps/Queue.rt").read_text(), d, "rv32im")
    subprocess.run(["bash", HERE / "build.sh", d, "0", "queue.cpp"], check=True)
    return read_image(d / "pair.elf")


def group(paths):
    buckets = {}
    for p in paths:
        ops = tuple(c[0] for c in p[2])
        buckets.setdefault(ops, []).append(p)
    return buckets


def compare(cpp, rust):
    # Each feasible input must pick exactly the same operation sequence.
    # Group by that sequence before comparing arguments and output states.
    a, b = group(cpp), group(rust)
    if a.keys() != b.keys():
        raise ValueError("different message or echo lengths")
    for key in a:
        left = z.Or(*(p[0] for p in a[key]))
        right = z.Or(*(p[0] for p in b[key]))
        if sat(z.Xor(left, right)) or changed(a[key], b[key]):
            raise ValueError(("different behavior", key))


def study(sdk):
    image = build(sdk)
    entries = []
    for i, name in enumerate(("setup", "loop", "producer", "consumer")):
        cpp, cpcs = paths("Queue", image, i, False)
        rust, rpcs = paths("Queue", image, i, True)
        print(name, len(cpp), len(rust), flush=True)
        compare(cpp, rust)
        if i == 1:
            (pc,) = [x for x in rpcs if image[1][x] == 0x3E800593]
            code = dict(image[1])
            code[pc] ^= 1 << 20
            bad, _ = paths("Queue", (image[0], code, *image[2:]), i, True)
            if not changed(cpp, bad):
                raise ValueError("missed loop-delay mutation")
        entries.append(
            dict(
                name=name,
                cpp=len(cpp),
                rust=len(rust),
                cpp_words=len(cpcs),
                rust_words=len(rpcs),
                longest=max(p[3] for p in cpp + rust),
            )
        )
    obj = dict(
        name="Queue",
        image=image[-1],
        difference="unsat",
        changed_delay="sat",
        entries=entries,
    )
    (OUT / "queue.json").write_text(json.dumps(obj, indent=2) + "\n")


if __name__ == "__main__":
    study(Path(sys.argv[1]))
