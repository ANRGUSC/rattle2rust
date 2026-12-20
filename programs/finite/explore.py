"""Extract a complete Mealy table over each declared C++ fixture alphabet."""

import hashlib, json, re, sys, subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from lift import ROOT, lift

out = ROOT / "build/finite"
TOUCH = ["TouchRead", "TouchButton", "TouchInterrupt", "TouchButtonV2"]
BOOT = (0, 0, 0)


def alphabet(name):
    if name in TOUCH:
        k = TOUCH.index(name)
        return (
            [BOOT]
            + [(2, i, 0) for i in range([0, 1, 2, 2][k])]
            + [
                (1, 0, v)
                for v in (
                    [0, 1, 39, 40, 41, 65535],
                    [0, 39, 40, 41, 65535],
                    [0],
                    range(4),
                )[k]
            ]
        )
    if name in ("CIBoardsTest", "SerialToSerialBT"):
        return [BOOT] + [(1, m, x) for m in range(4) for x in range(256)]
    if name == "MinimalDiagnostics":
        return [(0, i, 0) for i in range(8)] + [(1, 0, 0)]
    if name == "ConsumerControl":
        return [BOOT, (1, 0, 0), (1, 1, 0)]
    if name == "SimpleNode":
        return [BOOT] + [(1, i, 0) for i in range(5)]
    if name == "SimpleCLI":
        return [BOOT, (1, 0, 0)]
    raise ValueError(name)


def cpp(d, name, sdk):
    rows = json.loads((HERE.parent / "frozen.json").read_text())["programs"]
    (r,) = [r for r in rows if r["path"].endswith("/" + name + ".ino")]
    b = (sdk / r["path"]).read_bytes()
    if hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest() != r["blob"]:
        raise ValueError(name)
    (d / "source.ino").write_bytes(b)
    for h in re.findall(rb'#include [<"]([\w.-]+.h)[>"]', b):
        (d / h.decode()).touch()
    kind = TOUCH.index(name) if name in TOUCH else -1
    folder = HERE.parent / ("touch" if kind >= 0 else "apps")
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            f"-DKIND={kind}",
            f'-DBUTTON={int(name=="ConsumerControl")}',
            "-I",
            d,
            folder / "original.cpp",
            "-o",
            d / "native",
        ],
        check=True,
    )
    return (folder / (name + ".rt")).read_bytes()


def run(d, events):
    data = "".join("%d %d %d\n" % e for e in events)
    lines = subprocess.check_output(
        [d / "native"], input=data, text=True, timeout=15
    ).splitlines()
    result = []
    for event, line in zip(events, lines, strict=True):
        log, mem = line.split("|")
        v = list(map(int, log.split()))
        if len(v) % 4:
            raise ValueError(line)
        words = list(map(int, mem.split()))
        result.append(
            (
                [v[i : i + 4] for i in range(0, len(v), 4)],
                words + [0] * (128 - len(words)),
            )
        )
    return result


def table(sdk, name):
    d = out / name
    d.mkdir(parents=True, exist_ok=True)
    src = cpp(d, name, sdk)
    actions = alphabet(name)
    # Index zero denotes cold start. Every input there first runs setup.
    # Once booted, a setup input reboots and all other inputs dispatch normally.
    states = [[0] * 128]
    paths = [[]]
    rows = []
    for i, path in enumerate(paths):
        choices = actions if path else [a if a[0] == 0 else BOOT for a in actions]
        stride = len(path) + 1

        def probes(test):
            res = run(d, [e for a in test for e in path + [a]])
            if path and any(
                res[k - 1][1] != states[i] for k in range(len(path), len(res), stride)
            ):
                raise ValueError("prefix state")
            return res[stride - 1 :: stride]

        forward = probes(choices)
        if forward != probes(reversed(choices))[::-1]:
            raise ValueError("fixture order dependence")
        row = []
        for a, (calls, post) in zip(choices, forward, strict=True):
            if post not in states[1:]:
                paths.append(path + [a])
                states.append(post)
            row.append(
                dict(
                    code=a[0],
                    arg=a[1] if name in TOUCH else 0,
                    calls=calls,
                    target=states.index(post, 1),
                )
            )
        rows.append(row)
    data = dict(
        port=dict(name=name, trace=[], **lift(src)),
        states=states,
        rows=rows,
        width=len(actions),
    )
    for k, v in [("alphabet", actions), ("table", data)]:
        (d / (k + ".json")).write_text(json.dumps(v, separators=(",", ":")))
    text = f"""import Complete
open FiniteApp
def src := include_str "table.json"
theorem valid : checked src = true := by native_decide
def arbitrarySchedules := correspondence src valid
#print axioms arbitrarySchedules
"""
    (d / "Test.lean").write_text(text)
    subprocess.run(["lean", "-s", "65536", d / "Test.lean"], check=True)
    print(name, len(states), len(actions), flush=True)
    digest = lambda file: hashlib.sha256((d / file).read_bytes()).hexdigest()
    return dict(
        name=name,
        states_including_cold=len(states),
        inputs=len(actions),
        edges=len(actions) * len(states),
        fixture=digest("source.ino"),
        port=hashlib.sha256(src).hexdigest(),
        table=digest("table.json"),
        alphabet=digest("alphabet.json"),
    )


if __name__ == "__main__":
    results = []
    for n in TOUCH + [
        "CIBoardsTest",
        "ConsumerControl",
        "MinimalDiagnostics",
        "SerialToSerialBT",
        "SimpleCLI",
        "SimpleNode",
    ]:
        results.append(table(Path(sys.argv[1]), n))
    (out / "results.json").write_text(json.dumps(results, indent=2) + "\n")
