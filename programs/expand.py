"""Generate Rattle control projections with external C++ effects."""

from graph import build, HERE
from compare import ROOT, check
from lift import lift
import json, sys, hashlib
from pathlib import Path


def render(g):
    lines = ["        let mut edges = 0u32;"]
    for i, n in enumerate(g["nodes"][1:], 1):
        if not (0 <= n["yes"] < len(g["nodes"]) and 0 <= n["no"] < len(g["nodes"])):
            raise ValueError(n)
        bits = n["yes"] * 65536 + n["no"]
        lines.append(f"        if pc == {i} {{ edges = {bits}; }}")
    return (
        (HERE / "Control.rt")
        .read_text()
        .replace("        let edges = io(800,pc,0);", "\n".join(lines))
    )


def cases(out, sdk, split):
    summary = []
    for g in build(sdk, split):
        name = "case" + str(g["index"]).zfill(3)
        d = out / name
        d.mkdir(exist_ok=True, parents=True)
        (d / "graph.json").write_text(json.dumps(g, indent=2))
        source = render(g).encode()
        (d / "program.rt").write_bytes(source)
        trace = [(0, 0, 0, 0), (0, 1, 0, 0)]
        expected = [0, 0]
        nodes = g["nodes"][1:]
        for pc, node in enumerate(nodes, 1):
            for v, key in enumerate(["no", "yes"]):
                trace.extend([(0, 0, pc, 0), (0, 1, 0, 0), (801, pc, 0, v)])
                expected.extend([pc, node[key]])
        summary.append(
            dict(
                path=g["path"],
                name=name,
                entries=len(g["entries"]),
                nodes=len(nodes),
                guards=sum(n["kind"] == "guard" for n in nodes),
                opaque=sum(n["kind"] == "opaque" for n in nodes),
                parse_error=g["parse_error"],
                port=hashlib.sha256(source).hexdigest(),
            )
        )
        yield dict(name=name, **lift(source), trace=trace, expected=expected)
    (out / "coverage.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    split = sys.argv[2]
    out = ROOT / "build/control" / split
    check(
        (
            out,
            list(cases(out, Path(sys.argv[1]), split)),
            {"dev": 80, "held": 20}[split],
        )
    )
