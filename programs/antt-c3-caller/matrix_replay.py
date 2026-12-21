"""Compare every decision in the bounded C3 matrix with a direct fixture policy."""
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path
import re
import selectors
import subprocess
import sys
import time


def cases():
    # Outermost dimension changes slowest. Independent of the firmware's
    # mixed-radix decoder, entry chains, instruction scans and packed results.
    for collision, mismatch, foreign, stale, missing, lanes in product((False, True), repeat=6):
        for read, gap, key, src in product(("never", "before", "after"), (0, 8, 16),
                                            (-8, 0, 8, 16), (-2147483632, 0, 32, 2147483615)):
            eligible = (lanes and read == "never" and gap == 8
                        and not (missing or foreign or stale or mismatch))
            mask = {0: 1, 8: 2}.get(key, 0) if eligible else 0
            yield mask, collision, (src, key, gap, read, lanes, missing, stale, foreign, mismatch, collision)


def decode(data):
    lines = data.replace(b"\r\n", b"\n").splitlines()
    if lines[:1] == [b"Not initializing SPI Flash"]:
        lines = lines[1:]
    if not lines or lines[-1] != b"DONE":
        raise ValueError("incomplete UART matrix")
    masks = []
    for line in lines[:-1]:
        match = re.fullmatch(rb"MATRIX ([0-9a-f]{8}) ([0-9a-f]{8})", line)
        if not match or int(match[1], 16) != len(masks):
            raise ValueError(f"missing, duplicated or malformed UART row: {line!r}")
        packed = int(match[2], 16)
        masks.extend((packed >> shift) & 3 for shift in range(0, 32, 2))
    return masks


def observe(qemu, image):
    cmd = [qemu, "-M", "esp32c3", "-nographic", "-nic", "none",
           "-device", f"loader,file={image.resolve()},cpu-num=0"]
    data = bytearray()
    with subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT) as proc:
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(proc.stdout, selectors.EVENT_READ)
                deadline = time.monotonic() + 60
                while time.monotonic() < deadline:
                    if not selector.select(0.2):
                        continue
                    chunk = proc.stdout.read1(4096)
                    if not chunk:
                        break
                    data.extend(chunk)
                    if b"PANIC" in data or len(data) > 65536:
                        raise ValueError(f"unexpected firmware output: {data[-100:]!r}")
                    if data.endswith((b"DONE\n", b"DONE\r\n")):
                        break
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    proc.kill()
    return decode(bytes(data))


def check(masks, broken):
    pop = list(cases())
    if len(pop) != 9216 or len(masks) != len(pop) or len(broken) != len(pop):
        raise ValueError("incomplete decision matrix")
    for i, (mask, collision, inputs) in enumerate(pop):
        if masks[i] != mask or broken[i] != (0 if collision else mask):
            raise ValueError(f"case {i} {inputs}: expected {mask}, observed {masks[i]}, mutant {broken[i]}")
    changed = [i for i, (a, b) in enumerate(zip(masks, broken)) if a != b]
    if len(changed) != 8:
        raise ValueError("matrix failed to distinguish the broken chain")
    return dict(total=len(masks), masks=Counter(masks), changed=changed)


if __name__ == "__main__":
    original, mutant = map(Path, sys.argv[2:4])
    path = original.with_suffix(".json")
    path.unlink(missing_ok=True)
    a, b = [observe(sys.argv[1], image) for image in (original, mutant)]
    summary = check(a, b)
    summary["images"] = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in (original, mutant)}
    summary["decisions_sha256"] = hashlib.sha256(bytes(a)).hexdigest()
    path.write_text(json.dumps(summary, indent=2) + "\n")
    print("C3 matrix:", summary)
