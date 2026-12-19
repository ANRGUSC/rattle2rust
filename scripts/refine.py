"""Retry proof generation on unchanged binaries in a separate report after rule development."""

from r2r.proof import prepare, verify, ROOT
from r2r.front import parse, demand
from r2r.build import command
import json, hashlib, time

out = ROOT / "build/expanded"
d = json.loads((out / "results.json").read_text())
lift = prepare()
e = {"commit": command(["git", "rev-parse", "HEAD"], ROOT).strip(), "results": []}
for r in d["rows"]:
    if r.get("name") not in ("word_above", "alike"):
        continue
    f = parse(r["source"])[0]
    for t in ["rv32im", "rv32imc"]:
        elf = out / (f.name + "_" + t + ".elf")
        digest = hashlib.sha256(elf.read_bytes()).hexdigest()
        demand(digest == r[t]["elf_sha256"], "ELF drift")
        start = time.monotonic()
        level = verify(f, elf, lift)
        e["results"].append(
            dict(
                elf=elf.stem,
                level=level,
                elf_sha256=digest,
                seconds=time.monotonic() - start,
            )
        )
        print(elf.name, level)
(out / "refined.json").write_text(json.dumps(e, indent=1) + "\n")
