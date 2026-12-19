"""Post-freeze evaluation. Keep the original observations intact."""

from r2r.bench import benchmark
from r2r.proof import ROOT, prepare, verify, check
from r2r.build import command, build, emulate, qemu, vectors
from r2r.front import parse, demand
from pathlib import Path
import hashlib, json, shutil, time

folder = ROOT / "build" / "followup"
folder.mkdir(parents=True, exist_ok=True)
out = {
    "commit": command(["git", "rev-parse", "HEAD"], ROOT).strip(),
    "promoted": [],
    "held": [],
}


def save():
    (folder / "followup.json").write_text(json.dumps(out, indent=1) + "\n")


for row in json.loads((ROOT / "results/ablation.json").read_text()):
    if row["arm"] != "A":
        continue
    (f,) = parse(row["source"])
    for target in ["rv32im", "rv32imc"]:
        elf = build([f], folder, target)[f.name]
        cases = vectors(f)
        out["promoted"].append(
            dict(
                name=f.name,
                target=target,
                passed=emulate(elf, cases),
                qemu=qemu(elf, cases, target),
                calls=0,
            )
        )
save()
lift = prepare()
for row in sorted(
    json.loads((ROOT / "results/held.json").read_text())["rows"],
    key=lambda x: x.get("name", ""),
):
    if not row.get("translated"):
        continue
    (f,) = parse(row["source"])
    for target in ["rv32im", "rv32imc"]:
        elf = folder / (f.name + "_" + target + ".elf")
        old = ROOT / "build/blind" / elf.name
        if old.exists():
            shutil.copyfile(old, elf)
        else:
            build([f], folder, target)
        digest = hashlib.sha256(elf.read_bytes()).hexdigest()
        demand(
            digest == row[target]["elf_sha256"],
            "ELF drift. Copy evidence/held/*.elf to build/blind first.",
        )
        r = dict(elf=elf.stem, elf_sha256=digest)
        t = time.monotonic()
        try:
            if f.name in ("digit", "mixed"):
                name = "Cert_" + elf.stem
                file = folder / (name + ".lean")
                file.write_text(
                    lift.generate(elf.read_bytes(), name, state_only=True)
                    + "\n#print axioms "
                    + name
                    + ".correspondence\n"
                )
                check(file, [name + ".correspondence"])
                r["level"] = "state"
            else:
                r["level"] = verify(f, elf, lift)
        except Exception as e:
            r["error"] = str(e)[-320:]
        r["elapsed_s"] = time.monotonic() - t
        print(r, flush=True)
        out["held"].append(r)
        save()
