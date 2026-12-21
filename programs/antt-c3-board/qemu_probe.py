"""Step the pinned ELF in a fresh ESP32-C3 emulator over child-process pipes."""
import argparse
import json
import os
from pathlib import Path
import select
import struct
import subprocess
import tempfile
import time

from evidence import BASE, MASK, STACK, STEPS, baseline, check, digest, load_segment, rv, stack_image


class Child:
    """The subset of GDB packets used here, over QEMU's private stdio only."""

    def __init__(self, proc):
        self.proc = proc

    def request(self, payload):
        raw = payload.encode("ascii")
        self.proc.stdin.write(b"$" + raw + b"#%02x" % (sum(raw) & 255))
        self.proc.stdin.flush()
        reply = bytearray()
        deadline = time.monotonic() + 5
        while len(reply) < 3 or reply[-3] != ord("#"):
            wait = deadline - time.monotonic()
            check(wait > 0 and select.select([self.proc.stdout], [], [], wait)[0], "child timeout")
            part = self.proc.stdout.read1(4096)
            check(part and len(reply) < 4096, "incomplete or oversized GDB reply")
            reply.extend(part)
        body = reply[2:-3]
        check(reply.startswith(b"+$") and sum(body) & 255 == int(reply[-2:], 16),
              "invalid GDB packet")
        self.proc.stdin.write(b"+")
        self.proc.stdin.flush()
        return body.decode("ascii")

    def state(self):
        *regs, pc = struct.unpack("<33I", bytes.fromhex(self.request("g")))
        return pc, tuple(regs)

    def memory(self, base, size):
        data = bytes.fromhex(self.request(f"m{base:x},{size:x}"))
        check(len(data) == size, "short QEMU memory read")
        return data


def exercise(child, ref, uart, regs):
    check(child.request("?").startswith("T05") and child.state()[0] == BASE, "entry PC")
    check(child.memory(BASE, len(ref.segment)) == ref.segment, "initial ELF readback")
    # Nonzero saved registers and stack bytes reveal missing stores, even if
    # an all-zero reset would happen to leave the correct final frame.
    stack = bytearray(b"\xcc" * 48)
    check(child.request(f"M{STACK:x},30:{stack.hex()}") == "OK", "seed stack")
    words = struct.pack("<33I", *regs, BASE)
    check(child.request("G" + words.hex()) == "OK", "seed registers")
    states = [child.state()]
    check(states[0] == (BASE, regs) and child.memory(STACK, 48) == stack, "initial state")
    output = bytearray()
    for i in range(STEPS):
        stores = []
        expected = rv.step(*states[-1], ref.segment, [], stores)
        check(child.request("s").startswith("T05"), f"unexpected stop at {i}")
        states.append(child.state())
        check(states[-1] == expected, f"register divergence at {i}")
        for address, word in stores:
            if address == rv.UART:
                output.append(word)
            else:
                check(STACK <= address <= STACK + 44 and not address % 4, "unexpected RAM store")
                struct.pack_into("<I", stack, address - STACK, word)
        check(child.memory(STACK, 48) == stack, f"stack divergence at {i}")
        check(uart.read_bytes() == output, f"UART divergence at {i}")
    check(child.memory(BASE, len(ref.segment)) == ref.segment, "final ELF readback")
    check(stack == stack_image(regs) and output == ref.expected, "final stack or UART")
    report = rv.validate(states, ref.segment, ref.expected)
    return dict(initial_sha256=digest(words), stack_sha256=digest(stack), **report)


def run(binary, elf, ref, regs):
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        (root / "firmware.elf").write_bytes(elf)
        args = [binary, "-M", "esp32c3", "-nographic", "-nic", "none", "-monitor", "none",
                "-serial", "file:uart", "-device", "loader,file=firmware.elf,cpu-num=0",
                "-S", "-gdb", "stdio"]
        with subprocess.Popen(args, cwd=root, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            try:
                return exercise(Child(proc), ref, root / "uart", regs)
            finally:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    proc.kill()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    args = parser.parse_args()
    binary = os.environ.get("QEMU", "qemu-system-riscv32")
    version = subprocess.check_output([binary, "--version"], timeout=5).decode().splitlines()[0]
    check("esp_develop_9.0.0_20240606" in version, "expected the pinned Espressif QEMU")
    ref = baseline(args.run)
    elf = (args.run / "firmware.elf").read_bytes()
    load_segment(elf)
    seeds = {
        "reset": (0,) * 32,
        "ones": (0,) + (MASK,) * 31,
        "distinct": tuple(i * 0x9e3779b9 & MASK for i in range(32)),
    }
    cases = {name: run(binary, elf, ref, regs) for name, regs in seeds.items()}
    print(json.dumps(dict(kind="QEMU only", hardware_attested=False, emulator=version,
                          identities=ref.identities, cases=cases), indent=2))
