"""Validate the interleaved Queue task execution against the C++ fixture."""

import hashlib
import json
import subprocess
from collect import SDK, OUT, HERE, ROWS

folder = OUT / "023"


def native():
    row = ROWS[22]
    data = (SDK / row["path"]).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != row["blob"]:
        raise ValueError("Queue source drift")
    (folder / "source.ino").write_bytes(data)
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            "-I",
            folder,
            HERE.parent / "apps/queue.cpp",
            "-o",
            folder / "host",
        ],
        check=True,
    )


def reference(n, seed):
    events = [(0, 0, 0), (3, 0, 0), (2, n, seed)] + [(3, 0, 0), (2, 0, 0)] * 6
    trace = subprocess.check_output(
        [folder / "host"],
        text=True,
        timeout=10,
        input="".join("%d %d %d\n" % e for e in events),
    )
    messages, visible, read = [], [], 0
    for _, line in zip(events, trace.splitlines(), strict=True):
        calls = iter(map(int, line.split("|")[0].split()))
        msg = []
        for op, a, b, _ in zip(calls, calls, calls, calls, strict=True):
            if op == 823:
                read += 1
            if op == 864:
                assert a == len(msg)
                msg.append(b)
            if op == 865:
                assert a == len(msg)
                messages.append(msg)
            if op == 867:
                visible.append([a])
            if op == 869:
                assert a + 1 == len(visible[-1])
                visible[-1].append(b)
    if len(messages) != len(visible) or read != sum(map(len, messages)):
        raise ValueError("fixture incomplete")
    return dict(bytes=n, seed=seed, messages=messages, visible=visible, left=n - read)


def study():
    native()
    cases = [
        dict(**reference(n, seed), quantum=q)
        for n, seed in [
            (0, 0),
            (1, 65),
            (3, 255),
            (62, 10),
            (63, 0),
            (64, 222),
            (65, 123),
            (127, 201),
            (255, 240),
            (256, 5),
            (257, 6),
        ]
        for q in (1, 17, 127)
    ]
    data = json.dumps(cases, separators=(",", ":"))
    (folder / "inputs.json").write_text(data)
    module = folder / "Interleave.lean"
    module.write_text("""import Queue
open QueueDemo Lean
def exampleQueue := run (include_str "app.json") (include_str "../step.json")
    (include_str "queue.json") (include_str "inputs.json")
def main : IO Unit := do
  let stats ← IO.ofExcept exampleQueue
  IO.println (toJson stats).compress
""")
    text = subprocess.check_output(
        ["lean", "-s", "65536", "--run", module], text=True, timeout=480
    )
    stats = json.loads(text)
    metrics = []
    for case, (ticks, switches, peak, blocked, messages) in zip(
        cases, stats, strict=True
    ):
        metrics.append(
            dict(
                bytes=case["bytes"],
                seed=case["seed"],
                quantum=case["quantum"],
                ticks=ticks,
                switches=switches,
                peak=peak,
                blocked=blocked,
                messages=messages,
            )
        )
    proof = folder / "CheckedInterleave.lean"
    proof.write_text(
        module.read_text().split("def main")[0]
        + """
def agreesWithFixture : Bool := match exampleQueue with
  | .error _ => false
  | .ok x => (toJson x).compress == """
        + json.dumps(text.strip())
        + """
theorem agrees : agreesWithFixture = true := by native_decide
#print axioms agrees
"""
    )
    subprocess.run(["lean", "-s", "65536", proof], check=True, timeout=480)
    (OUT / "interleaved.json").write_text(
        json.dumps(
            dict(inputs=hashlib.sha256(data.encode()).hexdigest(), cases=metrics),
            indent=2,
        )
        + "\n"
    )
    print(
        len(stats),
        "schedules",
        sum(x[0] for x in stats),
        "ticks",
        sum(x[1] for x in stats),
        "switches",
    )


if __name__ == "__main__":
    study()
