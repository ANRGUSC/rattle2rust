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
    for r in rows("storage/certificates"):
        direct[r["name"]] = r["events"]
        finite[r["name"]] = r["inputs"]
    interactive = {r["name"] for r in rows("io/results")}
    for r in rows("pulses/results") + rows("events/results"):
        direct[r["name"]] = r["events"]
        interactive.add(r["name"])
    full = {p.stem for p in (HERE / "straight").glob("*.lean")} - {"Model"}
    aot = rows("aot/dev-machine") + rows("aot/held-machine")
    compressed = rows("aot/dev-compressed") + rows("aot/held-compressed")
    typed = rows("ssa/dev-results") + rows("ssa/held-results")
    symbolic = rows("ssa/dev-static") + rows("ssa/held-static")
    boards = rows("ssa/dev-c3") + rows("ssa/held-c3")
    if len(typed) != 100 or len(symbolic) != 100 or len(boards) != 100:
        raise ValueError("incomplete SSA study")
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
        "Calls count entries into virtual services under the responsive profile. Text reached combines three dynamic profiles and excludes the harness. "
        "The [AOT column](aot/) counts statically checked guest PCs in both linked RV32IM and RV32IMC translations, including harness and virtual services.",
        "",
        "The [typed translation](ssa/) starts from LLVM before instruction selection. Its columns give the number of basic blocks checked symbolically and the four paired C3 profiles. "
        "The partial trace at 73 has a separate [RV32IM setup proof](ssa/RetryCase.lean) for arbitrarily many retries. These counts are separate from direct events, AOT PCs and the three earlier image profiles.",
        "",
        "Direct events compare the C++ host fixture with handwritten or source-translated Rattle ([storage](storage/), [RMT](pulses/)). Table sizes count checked cells. "
        "[All replies](straight/) quantifies over 32-bit service replies. Boot covers legal wake histories. [FIFO](rtos/) includes a stall theorem and 2,050 paired runs. "
        "In the last column yes denotes the [symbolic study](finite/), Lean denotes additional [interactive pairs](io/). Ten symbolic pairs also have interactive proofs. Index 9 is the empty template. A dash means evidence is missing. "
        "All 100 lack unrestricted source equivalence and physical measurements.",
        "",
        "| # | Split | Sketch | Original C3 | Matched profiles | Calls | Text reached | AOT PCs | Typed blocks | Typed C3 | Direct events | Lean result | Direct RV32 pair |",
        "|---:|---|---|---|---:|---:|---:|---:|---:|---|---:|---|---|",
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
        if name in full:
            level += " + all replies"
        if name in interactive:
            level = "interactions" if level == "—" else level + " + interactions"
        pair = "yes" if name in machine else "Lean" if name in interactive else "—"
        m, c = aot[i - 1], compressed[i - 1]
        if not (
            m["index"] == c["index"] == i
            and m["words"] == c["words"] >= r["sketch_words"]
        ):
            raise ValueError("inconsistent AOT records")
        port, proof, board = typed[i - 1], symbolic[i - 1], boards[i - 1]
        if not (
            i == port["index"] == proof["index"] == board["index"]
            and name == port["name"]
            and port["ir"] == proof["ir"]
            and port["source"] == proof["source"] == board["source"]
            and port["blocks"] == proof["terms"]
            and [r["profile"] for r in board["results"]] == list(range(4))
        ):
            raise ValueError("inconsistent typed translation")
        partial = sum(t["terminal"] == "prefix" for t in board["results"])
        paired = "4" if not partial else f"{4-partial} + {partial} prefix"
        profiles = sum((i, mode) in seen for mode in range(3))
        lines.append(
            f'| {i} | {src["split"]} | {name} | {native[src["path"]]} | {profiles} | {b["imports_called"]} | {r["combined_visited"]}/{r["sketch_words"]} | {m["words"]} | {proof["terms"]} | {paired} | {direct.get(name,"—")} | {level} | {pair} |'
        )
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    print(render(), end="")
