"""Cross-check immutable results, image literals, audit output and shipped ELFs."""

import argparse
import hashlib
import json
import re
import tempfile
import shutil
from collections import Counter, defaultdict
from pathlib import Path
from r2r.proof import ROOT, prepare, audit, check
from r2r.front import demand, parse
from r2r.build import code


def read(path):
    return json.loads(path.read_text())


def check_evidence(kernel=False):
    evidence = ROOT / "evidence"
    manifest = read(evidence / "index.json")
    entry = {}
    for split in ["development", "challenge", "external", "held", "expanded"]:
        for row in read(ROOT / f"results/{split}.json")["rows"]:
            if not row["translated"]:
                continue
            for target in ["rv32im", "rv32imc"]:
                key = row["name"] + "_" + target
                if split == "expanded" and key in entry:
                    demand(
                        entry[key][2] == row[target]["elf_sha256"]
                        and entry[key][3].src == row["source"],
                        "frozen input drift",
                    )
                    continue
                demand(key not in entry, "duplicate " + key)
                rec = row[target]
                demand(rec["passed"] > 0 and rec["linked"], "test status")
                elf = evidence / "elf" / (key + ".elf")
                addr, raw = code(elf)
                digest = hashlib.sha256(elf.read_bytes()).hexdigest()
                demand(
                    digest == rec["elf_sha256"]
                    and hashlib.sha256(raw).hexdigest() == rec["text_sha256"],
                    key + " digest",
                )
                entry[key] = (addr, raw, digest, parse(row["source"])[0], split)
    demand(set(manifest) == set(entry), "ELF coverage mismatch")
    groups = defaultdict(list)
    levels = defaultdict(Counter)
    for key, record in manifest.items():
        levels[entry[key][-1]][record["level"]] += 1
        groups[record["module"]].append(key)
    if kernel:
        prepare()
    contracts = 0
    for module, keys in sorted(groups.items()):
        file = evidence / module
        text = file.read_text()
        demand(
            not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", text),
            "unsafe proof marker",
        )
        goals = []
        for key in keys:
            addr, raw, digest, f, split = entry[key]
            name = "Cert_" + key
            demand(text.count("namespace " + name + "\n") >= 1, name)
            pre, body = text.split("namespace " + name + "\n", 1)
            demand(
                pre.rsplit("SHA-256 ", 1)[-1].split()[0] == digest, "ELF digest " + name
            )
            img = body.split("def image :", 1)[1].split("def blocks", 1)[0]
            for field in ["base", "entry"]:
                demand(
                    int(re.search(field + r" := (0x[\da-fA-F]+)", img)[1], 16) == addr,
                    "address " + key,
                )
            literals = bytes(
                int(v, 16)
                for v in re.findall(
                    r"0x([a-fA-F0-9]+)", img.split("text := [", 1)[1].split("]", 1)[0]
                )
            )
            demand(literals == raw, "image bytes " + key)
            goals.append(name + ".correspondence")
            level = manifest[key]["level"]
            demand(level in ("state", "scalar", "application"), "proof level")
            if level != "state":
                goals.append(name + ".scalar_correct")
            if level == "application":
                goals.append(name + ".application")
                if any(k == "ensures" for k, _, _ in f.clauses):
                    contracts += 1
                    goals.append(name + ".satisfies")
                if (
                    any(k == "requires" for k, _, _ in f.clauses)
                    or "bool" in f.args.values()
                ):
                    goals.append(name + ".inhabited")
        audit(file.with_suffix(".audit").read_text(), goals)
        if kernel:
            with tempfile.TemporaryDirectory() as tmp:
                check(Path(shutil.copy(file, tmp)), goals)
    print(
        json.dumps(
            dict(
                elfs=len(entry),
                modules=len(groups),
                postconditions=contracts,
                levels=levels,
                kernel_rechecked=kernel,
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument(
        "--kernel",
        action="store_true",
        help="also re-elaborate every selected module in the pinned Lean environment",
    )
    check_evidence(p.parse_args().kernel)
