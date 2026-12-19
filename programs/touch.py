"""Generate complete transition tables from four unmodified touch sketches."""

from compare import ROOT, HERE, check
from lift import lift
from pathlib import Path
import sys, json, hashlib, subprocess, itertools, shutil

out = ROOT / "build/touch"


def build(sdk):
    for kind, name in enumerate(
        ["TouchRead", "TouchButton", "TouchInterrupt", "TouchButtonV2"]
    ):
        folder = out / name
        folder.mkdir(exist_ok=True, parents=True)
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
        (folder / "source.ino").write_bytes(data)
        (folder / "Arduino.h").touch()
        src = (HERE / "touch" / (name + ".rt")).read_bytes()
        (folder / "program.rt").write_bytes(src)
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-I",
                folder,
                "-DKIND=" + str(kind),
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                HERE / "touch/original.cpp",
                "-o",
                folder / "native",
            ],
            check=True,
        )
        boot = (0, 0, 0)
        actions = [(2, i, 0) for i in range([0, 1, 2, 2][kind])]
        samples = [
            [0, 1, 39, 40, 41, 65535],
            [0, 39, 40, 41, 65535],
            [0],
            [0, 1, 2, 3],
        ][kind]
        actions.extend((1, 0, v) for v in samples)

        def run(events):
            inp = "".join("%d %d %d\n" % e for e in events)
            log = subprocess.check_output(
                [folder / "native"], input=inp, text=True
            ).splitlines()
            assert len(log) == len(events)
            for (code, arg, _), line in zip(events, log):
                calls, mem = line.split("|")
                values = list(map(int, calls.split()))
                assert len(values) % 4 == 0
                yield [[0, code, arg, 0]] + [
                    values[i : i + 4] for i in range(0, len(values), 4)
                ], list(map(int, mem.split())) + [0] * 125

        # BFS reaches every state under the declared input alphabet.
        todo = [[boot]]
        paths = {}
        while todo:
            path = todo.pop(0)
            _, mem = list(run(path))[-1]
            key = tuple(mem)
            if key in paths:
                continue
            paths[key] = path
            todo.extend(path + [e] for e in actions)
        assert len(paths) == [1, 4, 4, 4][kind]
        events = [e for path in paths.values() for a in actions for e in path + [a]]
        trace = []
        expected = []
        for calls, mem in run(events):
            trace.extend(calls)
            expected.append(mem)
        print(name, len(paths), len(actions), flush=True)
        yield dict(name=name, **lift(src), trace=trace, expected=expected)


if __name__ == "__main__":
    check((out, list(build(Path(sys.argv[1]))), 4))
