#!/usr/bin/env python3
"""Look for a checked whole-workflow source artifact without substituting one."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PIN="3237c1496bb7566637d2bacf51c67d8c984d4e56"
ZLIB="rattle/examples/zlib"
PROOF_FILES={
    "README.md", "BUILD.bazel", "round_trip/BUILD.bazel", "round_trip/src/main.rt",
    "round_trip/proofs/Lib.antt", "round_trip/proofs/Guarantee.antt",
    "round_trip/proofs/Invariants.antt", "zip/src/lib.rt",
    "format/specs/Zlib.antt", "format/specs/Tables.antt",
}
NATIVE_LIBS={"std":"lib", "native":"lib/native", "native-text":"lib/native-text"}
base,output=map(lambda p:Path(p).resolve(),sys.argv[1:3])
output.mkdir()
tool=Path(os.environ.get("ANTT",base/"antt/target/release/antt"))
exporter=Path(os.environ.get("ANTT_EXPORT",base/"antt/target/release/antt-export"))

def git(*args):
    return subprocess.check_output(["git","-C",base,*args])

def read(path):
    return git("show",f"{PIN}:{path}")

if git("rev-parse","HEAD").decode().strip()!=PIN:
    raise ValueError("unexpected pinned Rattle revision")

tree=git("ls-tree","-r","--name-only",PIN,"--",ZLIB).decode().splitlines()
if not PROOF_FILES.issubset({p.removeprefix(ZLIB+"/") for p in tree}):
    raise ValueError("upstream proof inventory changed")
receipt={
    "revision":PIN,
    "claimed_whole_app_postcondition":"result ≡ Some data.now",
    "levels":list(range(11)),
    "whole_program_artifacts_in_zlib_tree":[],
    "sha256":{p:hashlib.sha256(read(f"{ZLIB}/{p}")).hexdigest() for p in sorted(PROOF_FILES)},
    "probes":{},
}
binary_like=r"(?:\.(?:rti|elf|bin|olean|checked|tgz|zip|wasm)$|/cache/|/checked/|/exports?/)"
receipt["whole_program_artifacts_in_zlib_tree"]=sorted(p for p in tree if re.search(binary_like,p))
if receipt["whole_program_artifacts_in_zlib_tree"]:
    raise ValueError("inspect discovered candidate artifacts before reporting the frontier")

for label,namespace in (("round_trip_proof","proofs"),("round_trip_official_prelude","proofs"),("full_zlib_spec","Rattle")):
    d=output/label
    (d/"src").mkdir(parents=True)
    project={"name":namespace,"mounts":{n:str(base/"antt"/path) for n,path in NATIVE_LIBS.items()},
             "native-extensions":["nat","char","string"]}
    (d/"antt-project.json").write_text(json.dumps(project)+"\n")
    if label=="round_trip_official_prelude":
        project["mounts"]["RattleGenerated"]=str(base/"rattle/logic/generated")
        (d/"antt-project.json").write_text(json.dumps(project)+"\n")
    if label.startswith("round_trip_"):
        for source in (f"{ZLIB}/"+s for s in sorted(PROOF_FILES) if s in ("round_trip/proofs/Lib.antt","round_trip/proofs/Guarantee.antt")):
            (d/"src"/Path(source).name).write_bytes(read(source))
    else:
        (d/"src/Lib.antt").write_text("pub mod format\n")
        target=d/"src/format/specs"
        target.mkdir(parents=True)
        (d/"src/format/Lib.antt").write_text("pub mod specs\n")
        for source in sorted(s for s in tree if s.startswith(f"{ZLIB}/format/specs/") and s.endswith(".antt")):
            (target/Path(source).name).write_bytes(read(source))
    env={**os.environ,"ANTT_CACHE_DIR":str(d/"cache")}
    r=subprocess.run([tool,"check","-j","2","src"],cwd=d,env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180,check=False)
    (d/"check.log").write_text(r.stdout)
    ex=subprocess.run([exporter,"--natives","-o",str(d/"checked.export"),"src"],
        cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180,check=False)
    (d/"export.log").write_text(ex.stdout)
    receipt["probes"][label]={
        "check_exit":r.returncode,"export_exit":ex.returncode,
        "checked_export_written":(d/"checked.export").exists(),
        "check_summary":r.stdout.splitlines()[-15:],
        "export_summary":ex.stdout.splitlines()[-15:],
    }
if any(row["check_exit"]==0 or row["export_exit"]==0 or row["checked_export_written"]
       for row in receipt["probes"].values()):
    raise ValueError("a proof or spec may now be exportable; inspect unabridged artifacts")
require={
    "round_trip_proof":r"Scope: module `RattleGenerated`: not found",
    "full_zlib_spec":r"Scope: module `Rattle\.format` has no `types`",
    "round_trip_official_prelude":r"Scope: module `Rattle(?:[.`]|Generated)",
}
for label,mark in require.items():
    if not re.search(mark,(output/label/"check.log").read_text()):
        raise ValueError(f"frontier changed: inspect {label}/check.log")
receipt["outcome"]="blocked: compiler-generated application dependencies absent"
receipt["lean_translation"]="not attempted on disconnected or unchecked source"
receipt["rv32_build"]="not attempted on a substitute implementation"
receipt["c3_emulation"]="not attempted for this whole application"
(output/"application-frontier.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,indent=2))
