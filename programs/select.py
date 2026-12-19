"""Reproduce the expansion using the same pinned Arduino core as espbench."""

import hashlib
import json
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent


def rank(s):
    return hashlib.sha256(("r2r-stage2-v1/" + s).encode()).digest()


def select(root):
    old = json.loads((HERE.parent / "espbench/programs.json").read_text())
    used = {r["path"] for r in old["programs"]}
    blobs = {r["blob"] for r in old["programs"]}
    groups = defaultdict(list)
    for f in sorted(root.glob("libraries/*/examples/**/*.ino")):
        path = f.relative_to(root).as_posix()
        if path in used:
            continue
        data = f.read_bytes()
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if blob in blobs:
            continue
        blobs.add(blob)
        parts = path.split("/")
        family = parts[1] if parts[1] != "ESP32" else "/".join(parts[1:4:2])
        groups[family].append(
            dict(path=path, blob=blob, family=family, bytes=len(data))
        )
    # Hold out complete families, using a deterministic subset sum.
    sizes = {0: ()}
    for g in sorted(groups, key=rank):
        if len(groups[g]) > 7:
            continue
        for n, previous in list(sizes.items()):
            sizes.setdefault(n + len(groups[g]), previous + (g,))
    held = sizes[20]
    dev = []
    for g in sorted(groups, key=rank):
        if g not in held:
            for i, r in enumerate(sorted(groups[g], key=lambda x: rank(x["path"]))):
                dev.append((i, rank(g), r))
    rows = [dict(r, split="dev") for _, _, r in sorted(dev)[:80]]
    rows.extend(dict(r, split="held") for g in held for r in groups[g])
    assert len(rows) == 100
    return dict(repo=old["repo"], revision=old["revision"], programs=rows)


if __name__ == "__main__":
    print(json.dumps(select(Path(sys.argv[1])), indent=2))
