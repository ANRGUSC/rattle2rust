"""Compile the original sketches against the in-memory file and clock fixture."""

from pathlib import Path
import hashlib, json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1] / "build/storage"
SDK = Path(os.environ["ARDUINO_CORE"])
ROWS = json.loads((HERE.parent / "frozen.json").read_bytes())["programs"]
DEV = [7, 11, 20, 25, 36, 44, 49, 57]
HELD = [85, 86]


def prepare(i):
    row = ROWS[i - 1]
    src = SDK / row["path"]
    data = src.read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != row["blob"]:
        raise ValueError(src)
    d = OUT / src.stem
    d.mkdir(parents=True, exist_ok=True)
    (d / "source.ino").write_bytes(data)
    for h in re.findall(r'#include [<"]([\w.-]+\.h)[>"]', data.decode()):
        (d / h).write_text(
            "#ifndef SKETCH_ONLY\n#include_next <time.h>\n#endif\n"
            if h == "time.h"
            else ""
        )
    subprocess.run(
        [
            "g++",
            "-E",
            "-P",
            "-x",
            "c++",
            "-std=c++17",
            "-nostdinc",
            "-DSKETCH_ONLY",
            "-I.",
            "source.ino",
            "-o",
            "input.cpp",
        ],
        check=True,
        cwd=d,
    )
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            "-I.",
            HERE / "device.cpp",
            "-o",
            "native",
        ],
        check=True,
        cwd=d,
    )
    with (d / "calls").open("wb") as f:
        subprocess.run([d / "native"], stdout=f, check=True, timeout=30)
    print(i, src.stem, (d / "calls").stat().st_size, flush=True)


if __name__ == "__main__":
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(prepare, {"dev": DEV, "held": HELD}[sys.argv[1]]))
