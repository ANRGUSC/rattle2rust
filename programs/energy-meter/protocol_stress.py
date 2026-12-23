"""Exercise fragmented, back-to-back, truncated and malformed frames in the
actual live ESP32-C3 ELF under QEMU. This oracle uses whole line decoding
independent of the modeled bounded parser; tests are not a universal proof."""
import hashlib
import os
from pathlib import Path
from random import Random
import selectors
import subprocess
import sys
import time
import json
from serial_protocol import frame, update

HEX = b"0123456789abcdef"


def oracle(payload, total):
    if len(payload) != 24 or any(x not in HEX for x in payload):
        return total, b"ERR\n"
    total = update(total, *(int(payload[i:i+8], 16) for i in (0, 8, 16)))
    return total, f"ENERGY {total:016x}\n".encode("ascii")


def stress(path):
    p = subprocess.Popen(
        [os.environ.get("QEMU", "qemu-system-riscv32"), "-M", "esp32c3",
         "-display", "none", "-serial", "stdio", "-monitor", "none", "-nic", "none",
         "-device", f"loader,file={path},cpu-num=0"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    rng = Random(20261223)
    sel = selectors.DefaultSelector()
    sel.register(p.stdout, selectors.EVENT_READ)
    pending = bytearray()
    digest = hashlib.sha256()
    def line():
        until = time.monotonic() + 5
        while b"\n" not in pending:
            if time.monotonic() >= until:
                raise TimeoutError("UART line deadline")
            if sel.select(.05):
                data = p.stdout.read1(4096)
                if not data:
                    raise EOFError("UART closed")
                pending.extend(data)
        n = pending.index(10) + 1
        result = bytes(pending[:n])
        del pending[:n]
        return result

    def send(data):
        p.stdin.write(data)
        p.stdin.flush()

    def quiet():
        if pending or sel.select(.06):
            raise ValueError("firmware emitted before LF")

    total = 0
    count = 0
    def expect(payload):
        nonlocal total, count
        total, expected = oracle(payload, total)
        got = line()
        if got != expected:
            raise ValueError((payload, expected, got, count))
        digest.update(got)
        count += 1

    try:
        ready = line()
        if ready == b"Not initializing SPI Flash\n":
            ready = line()
        if ready != b"READY\n":
            raise ValueError(ready)
        # Every possible split of a full frame and a truncated frame.
        for cut in range(25):
            payload = frame(1, 2, 5)[:-1]
            send(payload[:cut])
            quiet()
            send(payload[cut:] + b"\n")
            expect(payload)
        # Back-to-back short frames in one write, no host acknowledgment gap.
        for _ in range(12):
            batch = [b"", b"1"*23, frame(25000, 25000, 1000)[:-1]]
            send(b"\n".join(batch) + b"\n")
            for payload in batch:
                expect(payload)
        # Check malformed positions, boundaries, and invalid numeric values.
        payloads = [b"0"*n for n in (0, 1, 7, 8, 9, 15, 16, 17, 23, 24, 25, 48, 128, 500)]
        payloads += [b"0"*i + b"G" + b"0"*(23-i) for i in range(24)]
        payloads += [b"0"*i + b"\x00" + b"0"*(23-i) for i in range(24)]
        payloads += [b"0"*23 + b"\r", b"b"*24, b"f"*24]
        payloads += [frame(*values)[:-1] for values in
            [(0,0,0), (25000,25000,1000), (25001,0,1), (0,25001,1),
             (0,0,1001), (0xffffffff,0xffffffff,0xffffffff)]]
        for _ in range(512):
            if rng.randrange(4):
                payloads.append(frame(rng.randrange(25001), rng.randrange(25001),
                                      rng.randrange(1,1001))[:-1])
            else:
                # Include both well-formed and malformed random payloads.
                payloads.append(bytes(rng.choice(HEX + b"XYZ- ") for _ in range(rng.randrange(50))))
        rng.shuffle(payloads)
        for payload in payloads:
            # Keep each chunk small; allow the modeled UART time to drain so
            # this tests frame semantics, not unmodeled UART overrun behavior.
            i = 0
            while i < len(payload):
                n = rng.randrange(1, 9)
                send(payload[i:i+n])
                i += n
                if len(payload) > 64:
                    time.sleep(.004)
            send(b"\n")
            expect(payload)
        # Partial final payload stays silent; completing it resumes exactly.
        tail = frame(17, 18, 19)[:-1]
        send(tail[:13])
        quiet()
        send(tail[13:]+b"\n")
        expect(tail)
        if total <= 2**32:
            raise ValueError("test did not cross 32 bits")
        return {"frames":count, "total_uj":total, "output_sha256":digest.hexdigest()}
    finally:
        sel.close()
        p.terminate()
        p.wait(timeout=3)


if __name__ == "__main__":
    result = stress(Path(sys.argv[1]).resolve())
    print(json.dumps(result, indent=2))
