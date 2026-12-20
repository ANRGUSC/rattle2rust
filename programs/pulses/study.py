"""Exercise both the host and the linked C++ and Rust handlers."""

import os, sys, json, hashlib, subprocess
from pathlib import Path
from lower import translate

DATA = Path(__file__).resolve().parent
ROOT = DATA.parents[1]
OUT = ROOT / "build/pulses"
sys.path.insert(0, str(DATA.parent))
from compare import check
from lift import lift


def cases():
    rows = json.loads((DATA.parent / "frozen.json").read_bytes())["programs"]
    for i in [3, 32, 79]:
        row = rows[i - 1]
        path = Path(os.environ["ARDUINO_CORE"]) / row["path"]
        d = OUT / path.stem
        d.mkdir(parents=True, exist_ok=True)
        raw = path.read_bytes()
        if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != row["blob"]:
            raise ValueError(i)
        (d / "source.ino").write_bytes(raw)
        cpp = subprocess.check_output(
            [
                "g++",
                "-E",
                "-P",
                "-nostdinc",
                "-DHIGH=1",
                "-DLOW=0",
                "-x",
                "c++",
                "source.ino",
            ],
            cwd=d,
            text=True,
        )
        (d / "input.cpp").write_text(cpp)
        src = translate(cpp).encode()
        (d / "program.rt").write_bytes(src)
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                "-DHOST",
                "-I.",
                DATA / "device.cpp",
                "-o",
                "native",
            ],
            cwd=d,
            check=True,
        )
        trace, expected = [], []
        for mode in range(4):
            lines = subprocess.check_output(
                [d / "native", str(mode)], cwd=d, text=True, timeout=15
            ).splitlines()
            if len(lines) != 14:
                raise ValueError("event count")
            for k, line in enumerate(lines):
                obs, mem = line.split("|")
                trace.append([0, int(k > 0), 0, 0])
                values = list(map(int, obs.split()))
                if len(values) % 4:
                    raise ValueError("rows")
                trace.extend(values[j : j + 4] for j in range(0, len(values), 4))
                expected.append([int(mem)] + [0] * 127)
        print(i, path.stem, len(trace), flush=True)
        yield dict(name=path.stem, **lift(src), trace=trace, expected=expected)


if __name__ == "__main__":
    check((OUT, list(cases()), 3))
