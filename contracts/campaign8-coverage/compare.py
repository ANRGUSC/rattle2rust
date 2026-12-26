"""Fail unless a fresh evaluation reproduces the recorded rows, stage by stage."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
STAGES = ("parse", "scalar_export", "elf", "qemu", "source_totality", "machine_certificate",
          "expression_equivalence", "composition", "contract_export", "property")


def rows(path):
    return {r["id"]: r for r in json.loads(Path(path).read_text())["results"]}


def main(fresh, recorded=HERE / "evidence" / "development.json"):
    new, old = rows(fresh), rows(recorded)
    bad = [] if new.keys() == old.keys() else ["program lists differ"]
    for key in sorted(new.keys() & old.keys()):
        bad += [f"{key} {s}: {old[key][s]['status']} -> {new[key][s]['status']}"
                for s in STAGES if new[key][s]["status"] != old[key][s]["status"]]
        if new[key]["elf"].get("sha256") != old[key]["elf"].get("sha256"):
            bad.append(f"{key}: different ELF bytes")
    for stage in STAGES:
        done = sum(r[stage]["status"] in ("passed", "kernel") for r in new.values())
        print(f"{stage}: {done}/{len(new)}")
    if bad:
        raise SystemExit("\n".join(bad))


if __name__ == "__main__":
    main(*sys.argv[1:])
