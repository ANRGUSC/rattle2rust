"""Bind the checked sources and audits to the executable bytes in runs.json."""

import hashlib, json, re, zipfile
from fields import OUT, HERE, items
from prove import block
from r2r.proof import audit
from r2r.build import code
from r2r.front import demand


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def package():
    files = []
    ledger = json.loads((HERE / "runs.json").read_text())
    frozen = {(r["name"], r["arch"]): r for r in ledger}
    entries = list(items())
    demand(len(entries) == 100 and len(frozen) == 200, "wrong cohort")
    for arch in ("rv32im", "rv32imc"):
        for i in range(0, 100, 20):
            mod = OUT / f"Fields_{arch}_{i}.lean"
            log = mod.with_suffix(".audit")
            files.extend([mod, log])
            for row in entries[i : i + 20]:
                name = row[0].name
                run = frozen[name, arch]
                elf = OUT / (name + "_" + arch + ".elf")
                body, goals = block(*row, arch)
                demand(body in mod.read_text(), "changed proof")
                audit(log.read_text(), goals)
                address, raw = code(elf)
                image = body.split("def image :", 1)[1].split("def blocks", 1)[0]
                hexes = re.findall(r"0x([0-9a-fA-F]+)", image)
                demand(
                    [int(x, 16) for x in hexes[:2]] == [address, address],
                    "entry mismatch",
                )
                demand(
                    bytes(int(x, 16) for x in hexes[2:])
                    == raw
                    == bytes.fromhex(run["text"]),
                    "text mismatch",
                )
                demand(sha(elf) == run["elf"] and sha(elf) in body, "digest mismatch")
                files.append(elf)
    report = json.loads((HERE / "elaboration.json").read_text())
    demand(len(set(report["statements"])) == 600, "header audit")
    for path, key in [("Elaborated.antt", "sha256"), ("headers.tsv", "headers_sha256")]:
        demand(sha(OUT / path) == report[key], "header input changed")
        files.append(OUT / path)
    files.append(OUT / "elaboration.audit")
    with zipfile.ZipFile(OUT / "certificates.zip", "w") as z:
        for p in files:
            z.writestr(
                zipfile.ZipInfo(p.name),
                p.read_bytes(),
                compress_type=zipfile.ZIP_DEFLATED,
            )
    print(len(files), "artifacts", sha(OUT / "certificates.zip"))


if __name__ == "__main__":
    package()
