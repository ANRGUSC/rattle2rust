"""Regenerate original espbench host observations, verifying their frozen digests."""

import concurrent.futures, hashlib, json, sys, shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "espbench")]
import replay, evaluate, fetch


def prepare(r):
    name = Path(r["path"]).stem
    held = r["split"] == "held"
    p = (evaluate.FOLDER / name / (name + ".ino")) if held else fetch.OUT / r["path"]
    if len(sys.argv) > 1:
        p.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(Path(sys.argv[1]) / r["path"], p)
    if held:
        d, result = evaluate.reference(name)
    elif name == "Prefs2Struct":
        d = ROOT / "build/espbench/Prefs2Struct/original_size_error_only"
        d.mkdir(parents=True, exist_ok=True)
        (d / "Preferences.h").touch()
        (d / "original.cpp").write_text(
            '#include "device.hpp"\n#include "partial/preferences.hpp"\n'
            + fetch.fetch(r).read_text()
            + "\nint main(){emit(0,0);setup();emit(0,1);loop();}\n"
        )
        d, result = replay.record(d, name, r["blob"])
    else:
        d, result = replay.prepare(name)
    folder = fetch.ROOT / (
        "held" if held else "partial" if name == "Prefs2Struct" else ""
    )
    archived = next(
        row
        for row in json.loads((folder / "results.json").read_text())
        if row["sketch"] == name
    )
    if result["trace"] != archived["trace"]:
        raise ValueError(name)
    print(name, result["operations"], flush=True)


if __name__ == "__main__":
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        list(pool.map(prepare, fetch.manifest["programs"]))
