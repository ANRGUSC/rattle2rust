"""Build, run and check paired FreeRTOS tasks on the ESP32-C3 target."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "build/rtos"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def build():
    sys.path[:0] = [str(ROOT), str(HERE.parent / "image/board")]
    from r2r.program import export_c, compile_program
    from standalone import boot

    OUT.mkdir(exist_ok=True, parents=True)
    row = json.loads((HERE.parent / "frozen.json").read_bytes())["programs"][22]
    raw = (Path(os.environ["ARDUINO_CORE"]) / row["path"]).read_bytes()
    if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != row["blob"]:
        raise ValueError("Queue source mismatch")
    (OUT / "source.ino").write_bytes(raw)
    port = (HERE.parent / "apps/Queue.rt").read_bytes()
    identity = sha(raw + port + (HERE / "tasks.cpp").read_bytes())
    (OUT / "build.id").write_text(identity + "\n")
    lib = compile_program(port.decode(), OUT, "rv32imc")
    export_c(lib, OUT, "rv32imc")
    subprocess.run(["bash", HERE / "link.sh"], cwd=OUT, check=True)
    log = boot(OUT, timeout=180)
    (OUT / "uart.log").write_text(log)
    return verify(log, identity)


def verify(log, identity):
    if log.count("ESP-ROM:") != 1 or any(
        x in log
        for x in ("FAIL ", "abort()", "panic", "Guru Meditation", "assert failed")
    ):
        raise ValueError("boot failure")
    rows = [
        s
        for s in log.splitlines()
        if s.startswith(("QUEUE ", "RUN ", "MSG ", "APP done "))
    ]
    if not rows or rows[0] != "QUEUE " + identity or rows[-1] != "APP done 2050":
        raise ValueError(("wrong run", rows[:1], rows[-1:]))
    it = iter(rows[1:-1])
    saturated = []
    backlog = [0, 0]
    messages = consumed = echoed = waits = left = 0
    for i in range(2050):
        saturate = i >= 2048
        if saturate:
            n, seed, burst = [(945, 249, 63), (1100, 31, 55)][i - 2048]
        else:
            n = i % 1024
            seed = (73 * n + 11) & 255
            burst = 0 if i < 1024 else 63
        record = next(it).split()
        if record[0] != "RUN":
            raise ValueError(record)
        size, start, cap, k, count, high, full, blocks = map(int, record[1:])
        expected = n if burst else n % 256
        if (size, start, cap, k) != (n, seed, burst, expected) or blocks < 1:
            raise ValueError(("source accounting", i, record))
        chunk = burst or 63
        if (
            count != (k + chunk - 1) // chunk
            or high != (10 if saturate else int(k > 0))
            or full != int(saturate)
        ):
            raise ValueError(("queue accounting", i, record))
        if saturate:
            saturated.append(
                dict(input=n, burst=burst, messages=count, peak=high, full=full)
            )
        for j in range(0, k, chunk):
            data = bytes((seed + t) & 255 for t in range(j, min(j + chunk, k)))
            visible = data.split(b"\0", 1)[0]
            if next(it) != "MSG " + data.hex() + " " + (visible.hex() or "-"):
                raise ValueError(("payload", i, j))
            echoed += len(visible)
        consumed += k
        left += n - k
        if not saturate:
            backlog[i // 1024] += n - k
        messages += count
        waits += blocks
    if next(it, None) is not None:
        raise ValueError("trailing message")
    return dict(
        build_id=identity,
        cases=2050,
        messages=messages,
        bytes_consumed=consumed,
        echo_bytes=echoed,
        bytes_left=left,
        empty_receives=waits,
        saturation=saturated,
        unbounded_left=backlog[0],
        cap63_left=backlog[1],
        uart_sha256=sha(("\n".join(rows) + "\n").encode()),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--capture",
        type=Path,
        help="Check a UART capture. Does not establish its origin.",
    )
    args = parser.parse_args()
    if args.capture:
        record = json.loads((HERE / "results.json").read_bytes())
        if verify(args.capture.read_text(), record["build_id"]) != record:
            raise ValueError("capture mismatch")
        print("matched, origin unverified")
    else:
        result = build()
        text = json.dumps(result, indent=2) + "\n"
        (OUT / "results.json").write_text(text)
        print(text)
