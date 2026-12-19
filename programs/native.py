"""Build the upstream sketches unchanged, recording target limitations."""

import sys, json, hashlib, subprocess, shutil, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
target = "esp32:esp32:esp32c3:FlashMode=dio"


def main(sdk, split, large=False):
    rows = json.loads((HERE / "frozen.json").read_text())["programs"]
    base = HERE.parent / "build/expanded" / split
    out = base / "large" if large else base
    out.mkdir(parents=True, exist_ok=True)
    for i, r in reversed(list(enumerate(rows))):
        if r["split"] != split:
            continue
        source = sdk / r["path"]
        b = source.read_bytes()
        if hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest() != r["blob"]:
            raise ValueError(source)
        name = str(i).zfill(3)
        status = out / (name + ".json")
        if large:
            original = base / (name + ".log")
            if not original.exists() or "Sketch too big" not in original.read_text():
                continue
        if status.exists():
            continue
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp) / source.stem
            shutil.copytree(source.parent, folder)
            m = Path(tmp) / "images"
            try:
                p = subprocess.run(
                    [
                        "arduino-cli",
                        "compile",
                        "--jobs",
                        "2",
                        "--build-path",
                        str(Path(tmp) / "build"),
                        "-b",
                        target + (",PartitionScheme=huge_app" if large else ""),
                        "--output-dir",
                        str(m),
                        str(folder),
                    ],
                    timeout=360,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                )
                log = p.stdout.decode(errors="replace")
                result = dict(path=r["path"], linked=p.returncode == 0)
                if p.returncode == 0:
                    f = m / (source.name + ".bin")
                    result["bytes"] = f.stat().st_size
                    result["sha256"] = hashlib.sha256(f.read_bytes()).hexdigest()
            except subprocess.TimeoutExpired:
                log = "timeout"
                result = dict(path=r["path"], linked=False, timeout=True)
            (out / (name + ".log")).write_text(log)
            status.write_text(json.dumps(result))
            print(name, source.stem, result["linked"], flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2], "--large" in sys.argv)
