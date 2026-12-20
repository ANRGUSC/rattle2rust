"""Run native C++ and translated applications in fresh QEMU processes."""

import json, sys, subprocess, struct, re, resource, concurrent.futures as cf
from pathlib import Path
from elftools.elf.elffile import ELFFile
from frontend import OUT, HERE, manifest, select, sha
from fixture import fixture
from compile import compile_target, command


def link(i, d, arch, info):
    fixture(i, d, info)
    march = arch
    archive = compile_target(d, arch)
    try:
        command(
            [
                "riscv32-esp-elf-gcc",
                "-march=" + march,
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
                "-T",
                HERE / "map.ld",
                "reference.o",
                HERE / "abi.S",
                HERE / "host.c",
                "devices.S",
                HERE.parent / "image/runtime.S",
                archive,
                "-lgcc",
                "-o",
                arch,
            ],
            cwd=d,
        )
    finally:
        archive.unlink(missing_ok=True)
    p = d / arch
    buf = bytearray(p.read_bytes())
    with p.open("rb") as f:
        elf = ELFFile(f)
        cpp = elf.get_section_by_name(".cpp")
        entry = elf.get_section_by_name(".symtab").get_symbol_by_name("translated")[0]
        sec = elf.get_section(entry["st_shndx"])
        j = sec["sh_offset"] + entry["st_value"] - sec["sh_addr"]
        a, b = cpp["sh_offset"], cpp.data_size
        with (d / "reference.o").open("rb") as obj:
            for objsec in ELFFile(obj).iter_sections():
                if (
                    objsec["sh_flags"] & 4
                    and objsec.data_size
                    and not objsec.name.startswith((".text", ".iram", ".rtc.text"))
                ):
                    raise ValueError(("unaccounted executable input", objsec.name))
        if cpp["sh_addr"] != 65536 or b % 4:
            raise ValueError("unexpected IM layout")
        code = {s.name: sha(s.data()) for s in elf.iter_sections() if s["sh_flags"] & 4}
        if b < 4 or entry["st_size"] < 2 or not (j >= a + b or j < a):
            raise ValueError("text layout")
        buf[a : a + b] = bytes(b)
        out = d / (arch + ".isolated")
        out.write_bytes(buf)
        out.chmod(0o755)
        buf[j : j + 2] = (
            b"\x00\x00"
            if i == 9
            else b"\x82\x80" if arch.endswith("c") else b"\x67\x80"
        )
        if i != 9 and not arch.endswith("c"):
            buf[j + 2 : j + 4] = bytes(2)
        out = d / (arch + ".mutant")
        out.write_bytes(buf)
        out.chmod(0o755)
    return b, code


def execute(d, arch, profile, side):
    path = d / (arch + {"c": "", "p": ".isolated", "m": ".mutant"}[side])
    trace = d / f"{arch}.{profile}.pc"
    flags = (
        ["-one-insn-per-tb", "-d", "in_asm", "-D", str(trace)]
        if side == "c" and arch == "rv32im"
        else []
    )
    r = subprocess.run(
        ["qemu-riscv32", *flags, path, ("c" if side == "c" else "p") + str(profile)],
        capture_output=True,
        timeout=5,
    )
    (d / f"{arch}.{side}{profile}").write_bytes(r.stdout)
    if r.returncode and side != "m":
        raise ValueError(
            (arch, side, profile, r.returncode, len(r.stdout), r.stderr[-300:])
        )
    return r.stdout


def summarize(records, info):
    calls = []
    stages = []
    total = 0
    for itm in records:
        tag, key = itm[:2]
        if tag == "call":
            calls.append(key)
            total += 1
        if tag == "reply":
            if not calls or key != calls.pop():
                raise ValueError("unpaired reply")
        if tag == "state":
            if calls:
                raise ValueError("partial service")
            stages.append(key)
    end = records[-1][1]
    if end == len(info["symbols"]) + 1:
        if total != 2048:
            raise ValueError("early cutoff")
        terminal = "prefix"
    elif end:
        terminal = info["symbols"][end - 1]
        if not stages or stages[-1] != 10 or calls:
            raise ValueError("incomplete termination")
    else:
        if stages != [0, 1, 2, 3] or calls:
            raise ValueError("incomplete application")
        terminal = "return"
    return total, terminal


def check_priority(records, info, profile):
    # In ESP_NOW_Network the first priority print follows macAddress.
    # Check the arithmetic independently of agreement between both runs.
    key = info["symbols"].index("r2r_var_2")
    actual = [r[2][-1] for r in records if r[:2] == ("call", key)]
    if actual != [0x123450 + profile]:
        raise ValueError(("MAC address priority", actual))


def unpack(raw):
    ws = iter(struct.unpack("<%dI" % (len(raw) // 4), raw))

    def take(n):
        return [next(ws) for _ in range(n)]

    def blob():
        return take((next(ws) + 3) // 4)

    while True:
        kind = next(ws)
        key = next(ws)
        if kind == 1:
            yield ("call", key, take(next(ws)), blob())
        elif kind == 4:
            yield ("reply", key, next(ws))
        elif kind == 2:
            yield ("state", key, [(next(ws), blob()) for j in range(next(ws))])
        elif kind == 3:
            yield ("stop", key)
            if next(ws, None) is not None:
                raise ValueError("trailing bytes")
            return
        else:
            raise ValueError("malformed record")


def run(i, archs=("rv32im", "rv32imc"), profiles=(0,)):
    d = OUT / f"{i:03}"
    info = json.loads((d / "model.json").read_text())
    r = dict(
        index=i,
        name=Path(manifest()[i - 1]["path"]).stem,
        source=sha((d / "Program.rt").read_bytes()),
        model=sha((d / "model.json").read_bytes()),
        ir=sha((d / "source.ll").read_bytes()),
        global_bytes=sum(info["observed"].values()),
        **info["stats"],
    )
    for arch in archs:
        size, code = link(i, d, arch, info)
        covered = set()
        result = []
        for profile in profiles:
            ref = execute(d, arch, profile, "c")
            port = execute(d, arch, profile, "p")
            records = list(unpack(ref))
            if ref != port:
                pos = next(
                    (i for i, (a, b) in enumerate(zip(ref, port)) if a != b),
                    min(len(ref), len(port)),
                )
                raise ValueError(
                    (arch, profile, "difference", pos, len(ref), len(port))
                )
            n, terminal = summarize(records, info)
            if i == 8:
                check_priority(records, info, profile)
            if profile == 0 and terminal == "prefix":
                raise ValueError("incomplete ready case")
            if arch == "rv32im":
                trace = d / f"{arch}.{profile}.pc"
                pcs = {
                    int(x, 16)
                    for x in re.findall(rb"^0x([0-9a-f]+):", trace.read_bytes(), re.M)
                }
                covered.update(pc for pc in pcs if 65536 <= pc < 65536 + size)
                trace.unlink()
            if (n == 0) != (i == 9):
                raise ValueError(("empty", n))
            if profile == 0 and execute(d, arch, profile, "m") == ref:
                raise ValueError("mutation survived")
            result.append(
                dict(
                    profile=profile,
                    calls=n,
                    states=sum(t[0] == "state" for t in records),
                    terminal=terminal,
                    trace=sha(ref),
                )
            )
        if arch == "rv32im":
            if not covered or any(pc % 4 for pc in covered):
                raise ValueError("bad coverage")
            r.update(
                visited=len(covered),
                pc_sha256=sha(struct.pack(f"<{len(covered)}I", *sorted(covered))),
            )
        r[arch] = dict(cpp_bytes=size, text=code, mutant_rejected=True, results=result)
    return r


def attempt(i):
    try:
        r = run(i, ARCHS, PROFILES)
        print(i, "PASS", r["rv32im"]["results"][0]["calls"], flush=True)
        return r
    except Exception as e:
        print(i, "FAIL", str(e)[:240], flush=True)
        return dict(index=i, error=str(e))


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    split = sys.argv[1]
    ARCHS = ["rv32im"] if "fast" in sys.argv else ["rv32im", "rv32imc"]
    PROFILES = [0] if "fast" in sys.argv else [0, 1, 2, 3]
    with cf.ThreadPoolExecutor(4) as p:
        rows = list(p.map(attempt, select(split)))
    (OUT / (split + "-results.json")).write_text(json.dumps(rows, indent=2) + "\n")
    if any("error" in r for r in rows):
        sys.exit(1)
