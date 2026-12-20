"""Join the evidence by frozen path. Keep a missing application visible."""

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def rows(name):
    return json.loads((HERE / (name + ".json")).read_bytes())


def render():
    seeds = rows("frozen")["programs"]
    native = {r["path"]: r["status"] for r in rows("native")["cases"]}
    direct = {
        r["name"]: r["events"]
        for g in ("touch", "apps", "wake")
        for r in rows(g + "/states")
    }
    finite = {r["name"]: r["edges"] for r in rows("finite/results")}
    wake = {r["name"] for r in rows("wake/binary")}
    pairs = rows("finite/pairs") + rows("wake/binary") + [rows("finite/queue")]
    machine = {r["name"] for r in pairs if r["difference"] == "unsat"}
    observed = sum(
        (rows("image/" + g + "-observed")["evidence"] for g in ["all", "ready"]), []
    )
    seen = {(i, m) for i, m, _ in observed}
    lines = [
        "# Evidence for the second hundred",
        "",
        "Rows follow the [frozen manifest](frozen.json). The original C3 column refers to the upstream Arduino build. "
        "The [translated C3 runs](image/board/standalone.json) use an interpreter with simulated imports. "
        "Calls count entries into those imports in the responsive profile. Text coverage combines all three profiles and excludes the harness.",
        "",
        "Direct events use handwritten Rattle and the original C++ host fixture. A table entry gives the number of checked cells behind the arbitrary-sequence theorem. "
        "Boot means the optimized C++ equations and Rattle handler agree across legal wake histories. Queue has a FIFO invariant and 33 scheduled runs. "
        "The RV32 column covers paired symbolic checks under the [specified interfaces](finite/README.md). A dash means evidence is missing. "
        "All 100 lack unrestricted source equivalence and physical measurements.",
        "",
        "| # | Split | Sketch | Original C3 | Matched profiles | Calls | Text reached | Direct events | Lean result | RV32 pair |",
        "|---:|---|---|---|---:|---:|---:|---:|---|---|",
    ]
    for i, (src, r, b) in enumerate(
        zip(seeds, rows("image/ready"), rows("image/board/standalone"), strict=True), 1
    ):
        if r["index"] != i or b["index"] != i:
            raise ValueError("wrong index")
        name = Path(src["path"]).stem
        level = (
            f"table {finite[name]}"
            if name in finite
            else "boot" if name in wake else "FIFO" if name == "Queue" else "—"
        )
        profiles = sum((i, m) in seen for m in range(3))
        lines.append(
            f'| {i} | {src["split"]} | {name} | {native[src["path"]]} | {profiles} | {b["imports_called"]} | {r["combined_visited"]}/{r["sketch_words"]} | {direct.get(name,"—")} | {level} | {"yes" if name in machine else "—"} |'
        )
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    print(render(), end="")
