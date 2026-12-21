"""Optional upstream AnTT two-kernel recheck in an independent pinned checkout."""

import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

from evidence import require, sha256


def cache_order(bin_dir, args):
    """As bootstrap/recheck/caches.sh, using the resolved variant and actual link order."""
    execution_root = bin_dir.parents[2]
    caches = [execution_root / args[args.index("--checked-logic") + 1]]
    for word in args:
        if not word.endswith((".typing", ".theorem")):
            continue
        artifact = execution_root / word
        require(artifact.is_relative_to(bin_dir) and artifact.is_file(), f"missing artifact {artifact}")
        base = artifact.with_suffix("")
        if base.name != "round_trip":
            caches.append(base.with_suffix(".contracts.cache"))
        caches.append(base.with_suffix(".theorem.cache"))
        if artifact.suffix == ".typing":
            caches.append(base.with_suffix(".typing.cache"))
    caches.append(execution_root / (args[args.index("--output") + 1] + ".cache"))
    for cache in caches:
        require(cache.is_dir() and cache.resolve().is_relative_to(bin_dir), f"missing cache {cache}")
    require(len(caches) == len(set(caches)), "repeated proof cache")
    return caches


def claim_files(root, here, level):
    """Use the actual zero-status claim, with no dependence on generated application names."""
    guarantee = (root / "examples/zlib/round_trip/proofs/Guarantee.antt").read_text()
    imports = guarantee[guarantee.index("from RattleGuarantees."):guarantee.index("abbrev claim")]
    record = guarantee.split("claim = ", 1)[1].split("\nits_claim", 1)[0]
    require("status ≡ 0" in record and "some usual_assumptions" in record, "wrong guarantee")
    header = guarantee.split("-- What the verdict claims.", 1)[0]
    claim = header + imports + "abbrev pub claim : Inputs → Claim {0, 0}\nclaim _ = " + record
    directory = here / "claims"
    same = (directory / "verified.same").read_text()
    same = same.replace("Rattle-verified-", "Rattle-round_trip-").replace("{1}", f"{{{level}}}")
    (directory / "round_trip.antt").write_text(claim)
    (directory / "round_trip.same").write_text(same)
    # claim.sh needs a nonempty final mount. Use the library from the upstream cat replay.
    (directory / "round_trip.crates").write_text("std library/std\n")


def recheck(root, bin_dir, args, out, revision):
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip() == revision,
            "wrong independent checkout")
    require(not subprocess.check_output(["git", "status", "--porcelain"], cwd=root), "dirty recheck checkout")
    caches = cache_order(bin_dir, args)
    cargo = root / "build/cargo"
    subprocess.run(["cargo", "build", "--release", "--locked", "--target-dir", cargo,
                    "-p", "antt", "-p", "antt-core"], cwd=root.parent / "antt", check=True)
    antt, core = (cargo / "release" / name for name in ("antt", "antt-core"))
    # Read the universe of the checked main guarantee as upstream recheck.sh does.
    printed = [subprocess.check_output([antt, "print", file], text=True)
               for file in sorted(caches[-1].glob("Program*.oantt"))]
    [statement] = [line for data in printed for line in data.splitlines()
                   if re.match(r'^sealed "Program[-A-Za-z0-9_.\x27]*\.theorem"', line)]
    require("Rattle-round_trip-contracts.main-guarantee" in statement, "wrong claim")
    match = re.search(r'main-guarantee" ([0-9]+) ⊔', statement)
    level = int(match[1]) if match else 0

    with tempfile.TemporaryDirectory(dir=root / "build") as temp:
        # Upstream computes its root as ../.. relative to the scripts. Keep that layout.
        here = Path(temp)
        shutil.copytree(root / "bootstrap/recheck", here, dirs_exist_ok=True)
        claim_files(root, here, level)
        work = here / "work"
        env = dict(os.environ, ANTT=str(antt), ANTT_CORE=str(core), KERNEL="both", WORK=str(work))
        for key in ("MIR", "LISTING", "RUN_UNDER", "MAX_TYPE_DEPTH"):
            env.pop(key, None)
        subprocess.run([here / "recheck.sh", "round_trip", "-", *caches], cwd=root, env=env, check=True)
        files = [here / "claims/round_trip.antt", here / "claims/round_trip.same",
                 work / "final.core.antt", work / "final.listing"]
        for file in files:
            shutil.copyfile(file, out / file.name)
        return {"kernel": "both", "antt": sha256(antt), "antt_core": sha256(core),
                "scope": "cache-quoted MIR and main guarantee via upstream recheck.sh",
                "outputs": {f.name: sha256(out / f.name) for f in files}}
