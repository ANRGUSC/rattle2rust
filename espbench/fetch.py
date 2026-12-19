"""Only the development partition is available during porting."""

import json, hashlib, urllib.request, concurrent.futures, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT.parent / "build/sketches"
manifest = json.loads((ROOT / "programs.json").read_text())
dev = [r for r in manifest["programs"] if r["split"] == "dev"]


def fetch(row):
    if row not in dev:
        raise ValueError("outside development partition")
    target = OUT / row["path"]
    target.parent.mkdir(exist_ok=True, parents=True)
    for i in range(4):
        try:
            data = (
                target.read_bytes()
                if target.exists()
                else urllib.request.urlopen(
                    "https://raw.githubusercontent.com/"
                    + manifest["repo"]
                    + "/"
                    + manifest["revision"]
                    + "/"
                    + row["path"],
                    timeout=30,
                ).read()
            )
            if (
                hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
                != row["blob"]
            ):
                raise ValueError(row["path"])
            target.write_bytes(data)
            return target
        except OSError:
            if i == 3:
                raise
            time.sleep(i + 1)


if __name__ == "__main__":
    with concurrent.futures.ThreadPoolExecutor(6) as pool:
        print(len(list(pool.map(fetch, dev))), "development sketches verified")
