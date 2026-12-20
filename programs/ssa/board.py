"""Native C3 SRAM applications. Compare separate ROM boots over the UART."""

import io, sys, json, os, re, struct, traceback, concurrent.futures as cf
from elftools.elf.elffile import ELFFile
from esptool.bin_image import ESP32C3FirmwareImage, ImageSegment
from frontend import OUT, HERE, manifest, select, sha, LIBS
from fixture import fixture
from compile import compile_target, command
from run import unpack, summarize, check_priority

sys.path.insert(0, str(HERE.parent / "image/board"))
from standalone import boot

BOARD = HERE / "c3"
DROM = 0x3FC90000
IRAM = 0x40380000


def link(d, i, record, m):
    for file, key in [
        ("Program.rt", "source"),
        ("source.ll", "ir"),
        ("model.json", "model"),
    ]:
        if sha((d / file).read_bytes()) != record[key]:
            raise ValueError("input drift")
    if record["index"] != i:
        raise ValueError("manifest mismatch")
    fixture(i, d, m)
    # Import only the UART console. Linking the entire ROM symbol file
    # overrides the C++ fixture for rtc_get_reset_reason in ResetReason.
    rom = (LIBS / "esp32c3/ld/esp32c3.rom.ld").read_text()
    uart = []
    for name in ("uart_tx_one_char", "uart_tx_wait_idle"):
        (addr,) = re.findall("^" + name + r" = (0x[0-9a-fA-F]+);$", rom, re.M)
        uart.append("-Wl,--defsym=" + name + "=" + addr)
    archive = compile_target(d, "rv32imc")
    try:
        command(
            [
                "riscv32-esp-elf-gcc",
                "-march=rv32imc",
                "-mabi=ilp32",
                "-mno-relax",
                "-nostdlib",
                "-fno-builtin",
                "-fno-stack-protector",
                "-fno-strict-aliasing",
                "-msmall-data-limit=0",
                "-I.",
                "-Os",
                "-Wl,--no-relax,--gc-sections",
                "-DR2R_C3=1",
                f"""-DBUILD_ID="{i:03} {record['source']}\"""",
                "-T",
                BOARD / "ram.ld",
                *uart,
                "reference.o",
                HERE / "abi.S",
                BOARD / "entry.S",
                HERE / "host.c",
                "devices.S",
                HERE.parent / "image/runtime.S",
                archive,
                "-lgcc",
                "-o",
                "ram.elf",
            ],
            cwd=d,
        )
    finally:
        archive.unlink(missing_ok=True)
    return (d / "ram.elf").read_bytes()


def image(raw, side, profile, out):
    elf = ELFFile(io.BytesIO(raw))
    cpp = elf.get_section_by_name(".cpp")
    n = cpp.data_size

    def addr(sym):
        return elf.get_section_by_name(".symtab").get_symbol_by_name(sym)[0]["st_value"]

    if not (
        cpp["sh_addr"] == IRAM
        and n >= 4
        and n % 4 == 0
        and addr("selector") == DROM
        and addr("translated") >= IRAM + n
        and addr("ram_start") == elf.header.e_entry
    ):
        raise ValueError("C3 layout")
    im = ESP32C3FirmwareImage()
    im.entrypoint = addr("ram_start")
    im.flash_mode = 2
    im.flash_size_freq = 0x20
    im.max_rev_full = 65535
    for seg in elf.iter_segments():
        if seg["p_type"] != "PT_LOAD":
            continue
        a = seg["p_vaddr"]
        data = seg.data()
        if a == IRAM and data[:n] == cpp.data():
            if side == "p":
                data = bytes(n) + data[n:]
        elif a == DROM and data[:3] == b"c0\x00":
            data = f"{side}{profile}".encode() + data[2:]
        else:
            raise ValueError("bad segment")
        segment = ImageSegment(a, data)
        segment.name = ".code" if a == IRAM else ".globals"
        im.segments.append(segment)
    if len(im.segments) != 2:
        raise ValueError("missing segment")
    im.save(str(out))
    raw = out.read_bytes()
    loaded = ESP32C3FirmwareImage(io.BytesIO(raw))
    segs = {s.addr: s.data for s in loaded.segments}
    if (
        loaded.entrypoint != im.entrypoint
        or sha(raw[:-32]) != raw[-32:].hex()
        or segs[IRAM][:n] != (bytes(n) if side == "p" else cpp.data())
        or segs[DROM][:3] != f"{side}{profile}\0".encode()
    ):
        raise ValueError("ROM image drift")
    return raw


def launch(raw, side, profile, d, record):
    tag = f"{side}{profile}"
    payload = image(raw, side, profile, d / (tag + ".bin"))
    (d / "flash.bin").write_bytes(payload.ljust(4194304, b"\xff"))
    try:
        log = boot(d, marker=b"R2R end ", timeout=9)
    finally:
        for f in ("emulation.bin", "flash.bin"):
            (d / f).unlink(missing_ok=True)
    (d / (tag + ".log")).write_text(log)
    prefix = f"R2R begin {record['index']:03} {record['source']} {tag}\n"
    clean = log.replace("\r", "").removesuffix(
        "qemu-system-riscv32: warning: icount sleep disabled and no active timers\n"
    )
    if (
        clean.count("ESP-ROM:") != 1
        or clean.count(prefix) != 1
        or not clean.endswith("\nR2R end 00000000\n")
    ):
        raise ValueError(("boot", tag, clean[:300], clean[-130:]))
    data = clean.split(prefix)[1].split("\nR2R end ")[0]
    if not re.fullmatch("[0-9a-f\n]+", data):
        raise ValueError("invalid data")
    trace = b"".join(
        struct.pack("<I", v) for v, in struct.iter_unpack(">I", bytes.fromhex(data))
    )
    return trace, sha(payload), len(payload)


def run(i):
    d = OUT / f"{i:03}"
    out = d / "c3"
    out.mkdir(exist_ok=True)
    split = manifest()[i - 1]["split"]
    record = next(
        r
        for r in json.loads((HERE / (split + "-results.json")).read_bytes())
        if r["index"] == i
    )
    m = json.loads((d / "model.json").read_bytes())
    raw = link(d, i, record, m)
    results = []
    for profile in range(4):
        ref, code, _ = launch(raw, "c", profile, out, record)
        port, translation, n = launch(raw, "p", profile, out, record)
        if ref != port:
            raise ValueError(("trace mismatch", profile, len(ref), len(port)))
        records = list(unpack(ref))
        calls, end = summarize(records, m)
        if i == 8:
            check_priority(records, m, profile)
        old = record["rv32imc"]["results"][profile]
        if (calls, end) != (old["calls"], old["terminal"]):
            raise ValueError("endpoint drift")
        results.append(
            dict(
                profile=profile,
                calls=calls,
                terminal=end,
                trace=sha(ref),
                reference=code,
                translated=translation,
                bytes=n,
            )
        )
    return dict(index=i, source=record["source"], results=results)


def attempt(i):
    try:
        row = run(i)
        print(i, "matched", sum(r["calls"] for r in row["results"]), flush=True)
        return row
    except Exception as e:
        (OUT / f"{i:03}" / "boot-failure.log").write_text(traceback.format_exc())
        print(i, "FAILED", repr(e)[:700], flush=True)
        return dict(index=i, error=str(e))


if __name__ == "__main__":
    split = sys.argv[1]
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 3))) as p:
        rows = list(p.map(attempt, select(split)))
    if any("error" in r for r in rows):
        sys.exit(1)
    if split in ("dev", "held"):
        (OUT / (split + "-c3.json")).write_text(json.dumps(rows, indent=2) + "\n")
