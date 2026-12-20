"""Replay the original sketches under reset, interrupt and speech device events."""

from pathlib import Path
import hashlib, json, os, subprocess, sys
from ports import port

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1] / "build/events"
sys.path.insert(0, str(HERE.parent))
from compare import check
from lift import lift

IDS = [9, 16, 18, 28]
SR = (
    [(0, 0, 0)]
    + [(1, c, 0) for c in range(4)]
    + [(2, 0, 0)]
    + [(3, c, p) for c in range(5) for p in range(7)]
    + [(4, 0, 0)]
)


def events(i):
    if i == 16:
        return [
            (0, 0, a, b)
            for a in [*range(32), 4294967295]
            for b in [*range(32), 4294967295]
        ]
    ev = [(0, 0, 0, 0)]
    if i == 9:
        ev += [(1, 0, 0, 0)] * 5
    if i == 18:
        for n in [1, 1, 1, 3, 4, 255, 6, 253, 256, 3]:
            ev += [(2, 0, 0, 0)] * n + [(1, 0, 0, 0)]
    if i == 28:
        for arg in [*range(len(SR)), *reversed(range(len(SR)))]:
            ev.extend([(2, arg, 0, 0), (1, 0, 0, 0)])
    return ev


def cases():
    rows = json.loads((HERE.parent / "frozen.json").read_bytes())["programs"]
    for i in IDS:
        row = rows[i - 1]
        source = Path(os.environ["ARDUINO_CORE"]) / row["path"]
        d = OUT / source.stem
        d.mkdir(parents=True, exist_ok=True)
        raw = source.read_bytes()
        if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != row["blob"]:
            raise ValueError(i)
        (d / "source.ino").write_bytes(raw)
        (d / "sketch.h").write_text(f"#define SKETCH {i}\n")
        for h in ["esp32c3/rom/rtc.h", "ESP_I2S.h", "ESP_SR.h"]:
            (d / h).parent.mkdir(parents=True, exist_ok=True)
            (d / h).write_text("")
        if i == 28:
            code = "".join(
                f'extern "C" __attribute__((noinline)) void cb{j}(){{onSrEvent({a},{b},{c});}}\n'
                for j, (a, b, c) in enumerate(SR)
            )
            code += (
                "void (*const callbacks[])()={"
                + ",".join(f"cb{i}" for i in range(len(SR)))
                + "};\n"
            )
            (d / "callbacks.h").write_text(code)
        src = port(i, raw.decode())
        (d / "program.rt").write_bytes(src)
        subprocess.run(
            [
                "g++",
                "-I.",
                "-DHOST",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                "-std=c++17",
                HERE / "device.cpp",
                "-o",
                "native",
            ],
            cwd=d,
            check=True,
        )
        es = events(i)
        lines = subprocess.check_output(
            [d / "native"],
            cwd=d,
            text=True,
            input="".join("%u %u %u %u\n" % e for e in es),
            timeout=15,
        ).splitlines()
        trace = []
        expected = []
        for e, line in zip(es, lines, strict=True):
            obs, mem = line.split("|")
            trace.append([0, e[0], e[1], 0])
            values = list(map(int, obs.split()))
            if len(values) % 4:
                raise ValueError("rows")
            trace.extend(values[j : j + 4] for j in range(0, len(values), 4))
            expected.append(list(map(int, mem.split())) + [0] * 126)
        print(i, source.stem, len(trace), flush=True)
        yield dict(name=source.stem, **lift(src), trace=trace, expected=expected)


if __name__ == "__main__":
    check((OUT, list(cases()), len(IDS)))
