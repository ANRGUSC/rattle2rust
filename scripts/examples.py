"""Rebuild every demo. Keep proof failures and weaker levels visible."""

import json, time, hashlib
from r2r.front import parse
from r2r.build import build, emulate, qemu, vectors, command
from r2r.proof import prepare, verify, ROOT
from r2r.bench import TARGETS


def main():
    base = ROOT / "build" / "examples"
    base.mkdir(parents=True, exist_ok=True)
    lift = prepare()
    result = {"commit": command(["git", "rev-parse", "HEAD"], ROOT).strip(), "rows": []}
    for src in sorted((ROOT / "examples").glob("*.rt")):
        fs = parse(src.read_text())
        for target in TARGETS:
            binaries = build(fs, base, target)
            for f in fs:
                row = dict(example=src.name, name=f.name, target=target)
                result["rows"].append(row)
                elf = binaries[f.name]
                row["elf_sha256"] = hashlib.sha256(elf.read_bytes()).hexdigest()
                cases = vectors(f)
                row["passed"] = emulate(elf, cases)
                row["qemu"] = qemu(elf, cases, target)
                start = time.monotonic()
                try:
                    row["level"] = verify(f, elf, lift)
                except Exception as exc:
                    row["error"] = str(exc)[-320:]
                row["proof_s"] = time.monotonic() - start
                print(f.name, target, row.get("level", "error"), flush=True)
                (base / "examples.json").write_text(json.dumps(result, indent=1) + "\n")


if __name__ == "__main__":
    main()
