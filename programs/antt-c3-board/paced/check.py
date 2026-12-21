"""Build and test the separate, FIFO-aware integrator. No board access."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from evidence import BASE, check, digest, load_segment, oracle
from qemu_probe import Child
import firmware

# Fixed 32-bit instructions in uart.rs. Including the fences and branch
# displacement in the check prevents an accidental change of ordering.
SEND = bytes.fromhex(
    "b7020060 93030008 03a3c201 13530301 1373f33f "
    "e37a73fe 0f00f00f 23a0a200 0f00f00f 67800000"
)
ORIGINAL_UART = """fn uart(byte: u8) {
    unsafe { core::ptr::write_volatile(0x6000_0000usize as *mut u32, byte as u32) }
}"""


def build():
    rustc = firmware.build()
    original = Path("firmware.elf").read_bytes()
    primary = load_segment(original)
    source = Path("firmware.rs").read_text()
    check(source.count(ORIGINAL_UART) == 1, "unknown original UART source")
    Path("paced.rs").write_text(source.replace(ORIGINAL_UART, (HERE / "uart.rs").read_text()))
    layout = firmware.HERE.parent / "antt-c3-caller/layout.ld"
    args = [os.environ.get("RUSTC", "rustc"), "--target", "riscv32imc-unknown-none-elf",
            "-C", "opt-level=2", "-C", "panic=abort", "--edition", "2024", "--crate-type", "bin",
            "-C", "linker=" + os.environ.get("LLD", "ld.lld"), "-C", f"link-arg=-T{layout}",
            "-C", "link-arg=--no-relax", "-C", "link-arg=kernel.o", "paced.rs", "-o", "paced.elf"]
    if os.environ.get("RUST_SYSROOT"):
        args.extend(["--sysroot", os.environ["RUST_SYSROOT"]])
    subprocess.run(args, check=True)
    image = Path("paced.elf").read_bytes()
    for name in ("r2r_weighted", "r2r_advance"):
        check(firmware.window(original, name)[2] == firmware.window(image, name)[2],
              f"arithmetic leaf changed: {name}")
    start, offset, code = firmware.window(image, "uart_send")
    check(code == SEND, "unexpected linked UART instructions")
    main, _, body = firmware.window(image, "firmware_main")
    check(body.endswith(bytes.fromhex("73005010f5bf")), "unexpected WFI loop")
    # One bit raises the branch threshold to 129, allowing a store when full.
    mutant = bytearray(image)
    mutant[offset + 6] ^= 0x10
    check(struct.unpack_from("<I", mutant, offset+4)[0] == 0x08100393, "threshold mutation")
    Path("overflow-control.elf").write_bytes(mutant)
    return dict(rustc=rustc, baseline=digest(original), paced=digest(image),
                control=digest(mutant), uart_send=hex(start), wfi=hex(main + len(body)-6)), oracle(primary)[1]


def linked_data():
    """Generate data only. Lean decodes the actual little-endian bytes."""
    image = Path("paced.elf").read_bytes()
    phoff = struct.unpack_from("<I", image, 28)[0]
    _, offset, base, _, size, *_ = struct.unpack_from("<8I", image, phoff)
    segment = image[offset:offset+size]
    addr, _, _ = firmware.window(image, "uart_send")
    main, _, code = firmware.window(image, "firmware_main")
    sites = []
    i = 0
    while i < len(code):
        width = 4 if code[i] & 3 == 3 else 2
        # Select AUIPC ra,0 / JALR ra,imm(ra) pairs targeting the transmitter.
        if code[i:i+4] == bytes.fromhex("97000000"):
            jalr, = struct.unpack_from("<i", code, i+4)
            check(jalr & 0xfffff == 0x80e7, "unexpected call sequence")
            if main+i+(jalr >> 20) == addr:
                sites.append(main+i)
        i += width
    check(i == len(code) and base == BASE and len(sites) == 17, "unexpected caller layout")
    Path("LinkedData.lean").write_text(
        f"def imageBase : Nat := {base:#x}\ndef uartAddr : Nat := {addr:#x}\n"
        f"def linkedImage : List Nat := {list(segment)}\ndef callSites : List Nat := {sites}\n")
    return dict(image_sha256=digest(segment), call_sites=[hex(x) for x in sites])


def audit():
    goals = {"extract", "decode", "fallthrough", "store", "safe", "decreases", "all_steps", "eventual"}
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    check("version 4.37.1," in version, "expected Lean 4.37.1")
    reports = {}
    for module, expected in [("Backpressure", goals), ("LinkedData", set()),
                             ("Linked", {"links", "sample", "send", "transmit", "refines"})]:
        src = module + ".lean"
        if module != "LinkedData":
            shutil.copyfile(HERE / src, src)
        result = subprocess.run([lean, "-j1", "-s", "65536", "-o", module + ".olean", src],
                                env={**os.environ, "LEAN_PATH": str(Path.cwd())},
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        Path(module + ".audit").write_text(result.stdout)
        check(result.returncode == 0, result.stdout)
        matches = re.findall(
            r"'(?:Backpressure|Paced)\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
            result.stdout)
        check(len(matches) == len(expected) and {n for n, _ in matches} == expected,
              f"incomplete Lean audit: {module}")
        deps = {n: ax.split(", ") if ax else [] for n, ax in matches}
        check(all(set(xs) <= {"propext", "Classical.choice", "Quot.sound"} for xs in deps.values()),
              "unexpected dependency")
        reports.update(deps)
    return dict(lean=version, axioms=reports)


@contextmanager
def machine(qemu, image, uart, breaks):
    args = [qemu, "-M", "esp32c3", "-nographic", "-nic", "none", "-monitor", "none",
            "-serial", f"file:{uart}", "-device", f"loader,file={image},cpu-num=0", "-S", "-gdb", "stdio"]
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            child = Child(proc)
            check(child.request("?").startswith("T05") and child.state()[0] == BASE, "entry")
            for pc in breaks:
                check(child.request(f"Z1,{pc:x},4") == "OK", "emulator breakpoint")
            yield child
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()


def advance(child, cmd="c"):
    check(child.request(cmd).startswith("T05"), "unexpected emulator stop")
    return child.state()


def stress(qemu, send, stop, expected, control=False):
    """Substitute status reads only. QEMU executes the compare, branch and stores."""
    image = "overflow-control" if control else "paced"
    uart = Path(image + "-injected.uart")
    sample, store = send + 12, send + 28
    queue, delivered = bytearray(), bytearray()
    polls = stalls = stale = 0
    want = sample
    with machine(qemu, image + ".elf", uart, [sample, store, stop]) as child:
        for _ in range(512):
            pc, regs = advance(child)
            check(uart.read_bytes() == delivered + queue, "unexpected QEMU UART write")
            if pc == store and len(queue) == 128 and control:
                check(stalls == 1 and delivered + queue == expected[:128], "unexpected negative control")
                return {"rejected_before_store": 129, "occupancy": 128}
            check(pc == want, f"polling branch diverged at {pc:#x}")
            if pc == stop:
                check(not control and delivered + queue == expected, "incomplete payload")
                check((polls, stalls, stale) == (256, 96, 32), "wrong pressure schedule")
                return dict(polls=polls, full_polls=stalls, stale_full_polls=stale,
                            accepted=len(expected), remaining_at_wfi=len(queue))
            check(regs[5] == 0x60000000, "UART0 base")
            if pc == sample:
                count = len(queue)
                polls += 1
                # Set every unrelated status bit to catch a missing mask.
                raw = 0xfc00ffff | (count << 16)
                values = [*regs, pc]
                values[6] = raw
                check(child.request("G" + struct.pack("<33I", *values).hex()) == "OK", "inject")
                if count == 128:
                    stalls += 1
                    if stalls % 3 == 0:
                        # Drain after sampling. The count is now a conservative overestimate.
                        delivered.append(queue.pop(0))
                        stale += 1
                    want = sample
                else:
                    want = store
            else:
                check(len(queue) < 128 and regs[6] == len(queue), "FIFO overflow")
                check(regs[10] == expected[len(delivered) + len(queue)], "wrong byte")
                queue.append(regs[10])
                want = stop if len(delivered) + len(queue) == len(expected) else sample
            # Advance past the breakpoint before continuing to the next one.
            check(advance(child, "s")[0] == pc+4, "unexpected instruction width")
    raise ValueError("polling made insufficient progress")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path, help="new output directory")
    args = p.parse_args()
    args.out.mkdir()
    os.chdir(args.out)
    qemu = os.environ.get("QEMU", "qemu-system-riscv32")
    version = subprocess.check_output([qemu, "--version"], text=True).splitlines()[0]
    check("esp_develop_9.0.0_20240606" in version, "expected the pinned Espressif QEMU")
    target, expected = build()
    send, stop = int(target["uart_send"], 16), int(target["wfi"], 16)
    uart = Path("paced.uart")
    with machine(qemu, "paced.elf", uart, [stop]) as child:
        check(advance(child)[0] == stop and uart.read_bytes() == expected, "unpaced QEMU run")
    report = dict(kind="QEMU and abstract FIFO only", hardware_attested=False, emulator=version,
                  image=target, unpaced_uart_sha256=digest(expected),
                  pressure=stress(qemu, send, stop, expected),
                  mutant=stress(qemu, send, stop, expected, control=True),
                  linked=linked_data(), model=audit())
    Path("paced.json").write_text(json.dumps(report, indent=2) + "\n")
    print("FIFO model and QEMU passed:", report["pressure"], report["mutant"])


if __name__ == "__main__":
    main()
