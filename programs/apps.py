"""Regenerate the non-touch application comparisons with simulated devices."""

import sys, hashlib, json, re, subprocess
from pathlib import Path
from compare import ROOT, HERE, check
from lift import lift

out = ROOT / "build/apps"


def cases(sdk):
    for f in sorted((HERE / "apps").glob("*.rt")):
        name = f.stem
        d = out / name
        d.mkdir(exist_ok=True, parents=True)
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
        for header in re.findall(r'#include [<"]([\w.-]+.h)[>"]', data.decode()):
            (d / header).touch()
        src = f.read_bytes()
        (d / "program.rt").write_bytes(src)
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                "-DBUTTON=" + str(int(name == "ConsumerControl")),
                "-I",
                d,
                HERE / "apps/original.cpp",
                "-o",
                d / "native",
            ],
            check=True,
        )
        samples = range(256) if name in ("SerialToSerialBT", "CIBoardsTest") else [0]
        events = []
        for m in range(8):
            events.append((0, m, 0))
            for v in samples:
                for index in (m, m ^ 1, m ^ 1, m):
                    events.append((1, index, v))
        log = subprocess.check_output(
            [d / "native"],
            input="".join("%d %d %d\n" % e for e in events),
            text=True,
            timeout=15,
        )
        trace = []
        expected = []
        for (e, m, v), line in zip(events, log.splitlines(), strict=True):
            calls, mem = line.split("|")
            values = list(map(int, calls.split()))
            assert len(values) % 4 == 0
            trace.append((0, e, 0, 0))
            trace.extend(values[i : i + 4] for i in range(0, len(values), 4))
            expected.append([int(mem)] + [0] * 127)
        yield dict(name=name, **lift(src), trace=trace, expected=expected)


if __name__ == "__main__":
    check((out, list(cases(Path(sys.argv[1]))), 6))
