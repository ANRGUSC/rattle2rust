"""Parse every emitted function with the pinned grammar and compile safe Rust."""

import sys, os, concurrent.futures as cf
from frontend import ROOT, OUT, HERE, select, sha

sys.path.insert(0, str(ROOT))
from r2r.program import lower, compile_lowered
from r2r.grammar import grammar
from r2r.build import command


def syntax(i):
    d = OUT / f"{i:03}"
    src = (d / "Program.rt").read_text()
    parts = src.split("// ")
    entry = lower(parts[0], d)
    body = ["// " + chunk for chunk in parts[1:]]
    if not body or parts[0] + "".join(body) != src:
        raise ValueError("fragments")
    buf = ""
    for fn in body:
        if buf and len(buf) + len(fn) > 9500:
            grammar(buf, d / "grammar")
            buf = ""
        buf += fn
    grammar(buf, d / "grammar")
    (d / "validated.rs").write_text(entry + "".join(body))
    (d / "accepted").write_text(sha(src.encode()))
    print(i, "grammar", flush=True)


def compile_target(d, arch):
    src = (d / "Program.rt").read_text()
    if sha(src.encode()) != (d / "accepted").read_text():
        raise ValueError("unchecked source")
    code = (d / "validated.rs").read_text()
    if (
        code
        != "#![no_std]\n#![forbid(unsafe_code)]\npub type Device = fn(u32,u32,u32)->u32;\n"
        + src.split("// ")[0]
        + "\nconst _: fn(&mut [u32],u32,u32,Device) = program;\n"
        + src[len(src.split("// ")[0]) :]
    ):
        raise ValueError("Rust output drift")
    rlib = compile_lowered(code, d, arch)
    archive = d / ("lib" + arch + ".a")
    command(
        [
            "rustc",
            "+1.90.0",
            "--edition=2021",
            "--target",
            "riscv" + arch[2:] + "-unknown-none-elf",
            "--crate-type=staticlib",
            "--extern",
            "program=" + str(rlib),
            "-Copt-level=2",
            "-Cpanic=abort",
            "-Coverflow-checks=yes",
            "-Clto=fat",
            HERE.parent / "finite/wrapper.rs",
            "-o",
            archive,
        ]
    )
    return archive


def check(i):
    try:
        syntax(i)
    except Exception as e:
        print(i, "FAILED", e, flush=True)
        return False
    return True


if __name__ == "__main__":
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 3))) as p:
        if not all(list(p.map(check, select(sys.argv[1])))):
            sys.exit(1)
