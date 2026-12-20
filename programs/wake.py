"""One retained-counter boot at a time. Stop at the first sleep operation."""

from compare import HERE, ROOT, check
from lift import lift
import hashlib, sys, subprocess, json, itertools
from pathlib import Path

OUT = ROOT / "build/wake"


def cases(sdk):
    for port in sorted((HERE / "wake").glob("*.rt")):
        name = port.stem
        d = OUT / name
        (d / "driver").mkdir(exist_ok=True, parents=True)
        (d / "driver/rtc_io.h").touch()
        (row,) = [
            r
            for r in json.loads((HERE / "frozen.json").read_text())["programs"]
            if r["path"].endswith("/" + name + ".ino")
        ]
        data = (sdk / row["path"]).read_bytes()
        if (
            hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            != row["blob"]
        ):
            raise ValueError(name)
        (d / "source.ino").write_bytes(data)
        src = port.read_bytes()
        (d / "program.rt").write_bytes(src)
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-I",
                d,
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                HERE / "wake/original.cpp",
                "-o",
                d / "native",
            ],
            check=True,
        )
        events = list(
            itertools.product(
                [0, 1, 127, 65535, 2147483646],
                range(13),
                range(16) if name == "TouchWakeUp" else [0],
            )
        )
        result = subprocess.check_output(
            [d / "native"], text=True, input="".join("%d %d %d\n" % v for v in events)
        )
        trace, expected = [], []
        for (prior, cause, pad), line in zip(events, result.splitlines(), strict=True):
            calls, mem = line.split("|")
            v = list(map(int, calls.split()))
            if len(v) % 4 or v[-4] != 912 or int(mem) != prior + 1:
                raise ValueError(line)
            trace.append([0, 0, prior, 0])
            trace.extend(v[i : i + 4] for i in range(0, len(v), 4))
            expected.append([int(mem)] + [0] * 127)
        yield dict(name=name, **lift(src), trace=trace, expected=expected)


if __name__ == "__main__":
    check((OUT, list(cases(Path(sys.argv[1]))), 3))
