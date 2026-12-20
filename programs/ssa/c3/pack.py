"""Collect all paired ROM images, verify them and test their recorded UART traces."""

from pathlib import Path
import json, shutil, sys
from trial import pair, decode, sha, SOURCE

HERE = Path(__file__).resolve().parent
SSA = HERE.parent
BUILDS = SSA.parents[1] / "build/ssa"


def rows(tag):
    return sum(
        (
            json.loads((SSA / (s + "-" + tag + ".json")).read_bytes())
            for s in ["dev", "held"]
        ),
        [],
    )


def pack(dest):
    dest.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(HERE / "trial.py", dest / "trial.py")
    shutil.copyfile(HERE / "emulate.py", dest / "emulate.py")
    if (HERE / "README.md").exists():
        shutil.copyfile(HERE / "README.md", dest / "README.md")
    frozen = (SSA.parent / "frozen.json").read_bytes()
    if sha(frozen) != SOURCE:
        raise ValueError("manifest changed")
    records = json.loads(frozen)
    reports = rows("c3")
    (dest / "ports").mkdir()
    bad = 0
    for row, p in zip(reports, rows("results"), strict=True):
        i = row["index"]
        if (i, row["source"]) != (p["index"], p["source"]):
            raise ValueError("source mismatch")
        row["name"] = p["name"]
        original = records["programs"][i - 1]
        row["blob"] = original["blob"]
        row["upstream"] = (
            "https://github.com/"
            + records["repo"]
            + "/blob/"
            + records["revision"]
            + "/"
            + original["path"]
        )
        text = (BUILDS / f"{i:03}" / "Program.rt").read_bytes()
        if sha(text) != row["source"]:
            raise ValueError("unexpected translation")
        (dest / "ports" / f"{i:03}.rt").write_bytes(text)
        bundle = dest / "images" / f"{i:03}"
        bundle.mkdir(parents=True)
        for r in row["results"]:
            for side in "cp":
                tag = side + str(r["profile"])
                d = BUILDS / f"{i:03}" / "c3"
                shutil.copyfile(d / (tag + ".bin"), bundle / (tag + ".bin"))
                log = (d / (tag + ".log")).read_bytes()
                a = log.index(b"R2R begin ")
                b = log.index(b"\n", log.index(b"R2R end ")) + 1
                sample = log[a:b]
                decode(sample, row, r, side)
                edit = bytearray(sample)
                offset = sample.index(b"\n") + 1
                edit[offset] = ord("1") if edit[offset] == ord("0") else ord("0")
                for mutant in (
                    sample[:-1],
                    sample + sample,
                    bytes(edit),
                    sample.replace(b"R2R begin ", b"R2R begin 0", 1),
                ):
                    try:
                        decode(mutant, row, r, side)
                    except ValueError:
                        bad += 1
                    else:
                        raise ValueError("bad UART sample accepted")
            pair(dest, row, r)
    print("Rejected", bad, "corrupted captures")
    (dest / "manifest.json").write_text(
        json.dumps(dict(frozen=SOURCE, sketches=reports), indent=2) + "\n"
    )


if __name__ == "__main__":
    pack(Path(sys.argv[1]))
