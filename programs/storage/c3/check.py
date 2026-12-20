"""Boot the source translations using ESP-IDF LittleFS over disposable C3 flash."""

import ast, hashlib, json, re, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT), str(HERE.parent), str(ROOT / "programs/image/board")]
from standalone import boot
from r2r.program import export_c, compile_program
from lower import tag
from prepare import OUT, ROWS


def digest(data):
    return hashlib.sha256(data).hexdigest()


def oracle(d):
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            "-DEMPTY_VOLUME",
            "-I.",
            HERE.parent / "device.cpp",
            "-o",
            "clean",
        ],
        cwd=d,
        check=True,
    )
    result = subprocess.run(
        [d / "clean"], text=True, capture_output=True, timeout=20, check=True
    )
    words = list(map(int, result.stdout.split()))
    if len(words) % 4 or not words:
        raise ValueError("empty trace")
    if any(not r.startswith("FILE ") for r in result.stderr.splitlines()):
        raise ValueError(result.stderr)
    return [
        "OBS " + " ".join(map(str, words[j : j + 4])) for j in range(0, len(words), 4)
    ], sorted(result.stderr.splitlines())


def literals(d):
    strings = {"", "/"}
    for value in re.findall(r'"(?:[^"\\]|\\.)*"', (d / "input.cpp").read_text()):
        s = ast.literal_eval(value)
        strings.add(s)
        if s.startswith("/"):
            strings.update(s[:i] for i, c in enumerate(s) if c == "/")
    if len({tag(s) for s in strings}) != len(strings):
        raise ValueError("token collision")
    return (
        "static const char *const strings[] = {\n"
        + ",\n".join(map(json.dumps, sorted(strings)))
        + "\n};\n"
    )


def check(row, mutant=False):
    name = row["name"]
    i = row["index"]
    d = OUT / name
    src = (HERE.parent / (name + ".rt")).read_bytes()
    if digest(src) != row["port"] or (d / "program.rt").read_bytes() != src:
        raise ValueError("port drift")
    raw = (d / "source.ino").read_bytes()
    if (
        hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        != ROWS[i - 1]["blob"]
    ):
        raise ValueError("source drift")
    if mutant:
        if i != 57 or src.count(b"io(948,file,0);") != 3:
            raise ValueError("wrong negative control")
        src = src.replace(b"    io(948,file,0);\n", b"")
    out = d / ("mutant" if mutant else "c3")
    out.mkdir(exist_ok=True)
    lut = literals(d)
    (out / "literals.h").write_text(lut)
    identity = digest(src + lut.encode() + (HERE / "flash.c").read_bytes())
    (out / "build.id").write_text(identity + "\n")
    lib = compile_program(src.decode(), out, "rv32imc")
    export_c(lib, out, "rv32imc")
    build = subprocess.run(["bash", HERE / "image.sh"], cwd=out, capture_output=True)
    if build.returncode:
        raise ValueError(build.stderr[-2300:])
    log = boot(out, marker=b"FAIL " if mutant else b"APP done ", timeout=120)
    (out / "uart.log").write_text(log)
    exp, files = oracle(d)
    actual = [t for t in log.splitlines() if t.startswith("OBS ")]
    if mutant:
        # Compare the first observable divergence, even after removing the new
        # lifetime notifications from the oracle.
        plain = [x for x in exp if not x.startswith("OBS 948 ")]
        diff = next(
            ((i, a, b) for i, (a, b) in enumerate(zip(actual, plain)) if a != b), None
        )
        if (
            not diff
            or diff[1:] != ("OBS 937 7 0 0", "OBS 937 7 0 13")
            or "FAIL " not in log
            or "STORAGE " + identity not in log
        ):
            raise ValueError(("lifetime error escaped", diff))
        print("last-close mutation detected", diff, flush=True)
        return dict(
            index=i,
            source=digest(src),
            operation=diff[0],
            observed=diff[1],
            expected=diff[2],
        )
    if actual != exp:
        diff = next(
            ((j, a, b) for j, (a, b) in enumerate(zip(actual, exp)) if a != b), None
        )
        raise ValueError((name, len(actual), len(exp), diff, log[-420:]))
    listing = sorted(t for t in log.splitlines() if t.startswith("FILE "))
    if (
        listing != files
        or log.count("ESP-ROM:") != 1
        or log.count("STORAGE " + identity) != 1
        or "FAIL " in log
    ):
        raise ValueError((name, listing, files, log[-420:]))
    (total,) = re.findall(r"^APP done (\d+) (\d+)\r?$", log, re.M)
    written, read = map(int, total)
    before = (out / "flash.bin").read_bytes()[0x180000:0x3F0000]
    after = (out / "emulation.bin").read_bytes()[0x180000:0x3F0000]
    if not before or before != b"\xff" * len(before) or before == after:
        raise ValueError("unchanged partition")
    print(i, name, len(actual), written, read, flush=True)
    return dict(
        index=i,
        name=name,
        source=row["port"],
        build_id=identity,
        operations=len(actual),
        trace_sha256=digest(("\n".join(actual) + "\n").encode()),
        bulk_written=written,
        bulk_read=read,
        after_remount=listing,
    )


if __name__ == "__main__":
    rows = json.loads((HERE.parent / "certificates.json").read_bytes())
    if len(sys.argv) > 1:
        rows = [r for r in rows if str(r["index"]) in sys.argv[1:]]
    with ThreadPoolExecutor(3) as p:
        reports = list(p.map(check, rows))
    if len(reports) == 10:
        (target,) = [r for r in rows if r["index"] == 57]
        negative = check(target, True)
        (OUT / "lifetime.json").write_text(json.dumps(negative, indent=2) + "\n")
        (OUT / "flash.json").write_text(json.dumps(reports, indent=2) + "\n")
