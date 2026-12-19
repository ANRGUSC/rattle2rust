"""Verify the frozen manifest and the pinned source lines, online or offline."""

import csv, hashlib, json, sys, tarfile, io, urllib.request
from pathlib import Path
from functools import lru_cache
from r2r.front import demand

HERE = Path(__file__).resolve().parent


def frozen():
    for name, digest in [
        (
            "benchmark.tsv",
            "9c24b205757794b6ca94537e7674de18d0a68ab93880ca5b5ac09f9a2a271691",
        ),
        (
            "sources.json",
            "8c94c601ace6ef4b30e99d0cd0293b66b58c714eef243ebc54ca3e9a449f85d9",
        ),
    ]:
        demand(
            hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest,
            name + " differs from 85a3c4e",
        )
    with (HERE / "benchmark.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    demand(
        len(rows)
        == len({r["id"] for r in rows})
        == len({(r["file"], r["line"]) for r in rows})
        == 100,
        "duplicate",
    )
    return rows


@lru_cache(None)
def fetch(url):
    with urllib.request.urlopen(url, timeout=60) as f:
        return f.read()


def verify(directory=None):
    rows = frozen()
    pins = json.loads((HERE / "sources.json").read_text())
    for key, pin in pins.items():
        member = pin["member"]
        if directory:
            data = (Path(directory) / (member or key)).read_bytes()
        else:
            data = fetch(pin["url"])
            if member:
                with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
                    data = tar.extractfile(member).read()
        demand(hashlib.sha256(data).hexdigest() == pin["sha256"], key)
        for r in rows:
            if r["file"] == key:
                line = data.decode().splitlines()[int(r["line"]) - 1]
                demand(r["symbol"] in line, str((r, line)))
    demand({r["file"] for r in rows} == set(pins), "unmatched source")
    print(len(pins), "files,", len(rows), "functions verified")


if __name__ == "__main__":
    verify(*sys.argv[1:])
