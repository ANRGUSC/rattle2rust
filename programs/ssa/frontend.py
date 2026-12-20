"""Compile each hash-checked sketch to typed, pre-instruction-selection IR."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib, json, os, shlex, shutil, subprocess, sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "build/ssa"
sys.path.insert(0, str(HERE.parent / "image"))
from collect import compile_input, select, ROWS, LIBS

FROZEN = "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76"


def sha(b):
    return hashlib.sha256(b).hexdigest()


def manifest():
    raw = (HERE.parent / "frozen.json").read_bytes()
    if sha(raw) != FROZEN or json.loads(raw)["programs"] != ROWS:
        raise ValueError("frozen inputs changed")
    return ROWS


def compile_ir(i):
    record = manifest()[i - 1]
    src, chip, gcc, d, env = compile_input(i, OUT)
    g = Path(shutil.which(gcc[0])).resolve().parents[1]
    lib = LIBS / chip
    cxx = g / "riscv32-esp-elf/include/c++/14.2.0"
    prefixes = shlex.split((lib / "flags/includes").read_text())
    if any(k != "-iwithprefixbefore" for k in prefixes[::2]) or len(prefixes) % 2:
        raise ValueError("unknown SDK include convention")
    paths = [lib / "include" / p for p in prefixes[1::2]] + [
        cxx,
        cxx / "riscv32-esp-elf",
        cxx / "backward",
        g / "lib/gcc/riscv32-esp-elf/14.2.0/include",
        g / "riscv32-esp-elf/include",
    ]
    if gcc[3] != "-iprefix" or gcc[-4:] != ["-c", str(src), "-o", "sketch.o"]:
        raise ValueError("unexpected driver layout")
    cmd = [
        os.environ.get("CLANG", "clang"),
        "-target",
        "riscv32-unknown-elf",
        "-std=gnu++17",
        "-fno-rtti",
        "-nostdinc",
        "-nostdinc++",
        "-Wno-everything",
        "-fno-jump-tables",
        "-fno-vectorize",
        "-fno-slp-vectorize",
        # Clang 15 ignores SOURCE_DATE_EPOCH for these macros. Reproduce
        # the original compilation of WiFiClientShowPeerCredentials.
        '-D__DATE__="Dec 20 2026"',
        '-D__TIME__="06:23:18"',
        "-DCHIP_HAVE_CONFIG_H",
        gcc[2],
        *["-I" + str(p) for p in paths],
        *[a for a in gcc[6:-4] if a not in ("-mstrict-align", "-mno-relax")],
        "-S",
        "-emit-llvm",
        str(src),
        "-o",
        "source.ll",
    ]
    dest = d / "source.ll"
    dest.unlink(missing_ok=True)
    r = subprocess.run(cmd, cwd=d, capture_output=True, text=True, env=env)
    (d / "diagnostics").write_text(r.stderr)
    if r.returncode:
        print(
            i,
            src.stem,
            "failed",
            next(
                (s for s in r.stderr.splitlines() if "error:" in s), "see diagnostics"
            ),
            flush=True,
        )
        return None
    # Absolute build paths in the module header have no application meaning.
    text = dest.read_text()
    head = text.splitlines()
    if not head[0].startswith("; ModuleID = ") or not head[1].startswith(
        "source_filename = "
    ):
        raise ValueError("module header")
    text = 'source_filename = "' + record["path"] + '"\n' + "\n".join(head[2:]) + "\n"
    dest.write_text(text)
    print(i, src.stem, flush=True)
    return dict(
        index=i,
        name=src.stem,
        blob=record["blob"],
        chip=chip,
        ir=sha(dest.read_bytes()),
    )


if __name__ == "__main__":
    split = sys.argv[1]
    indices = select(split)
    with ThreadPoolExecutor(4) as pool:
        items = list(pool.map(compile_ir, indices))
    if None in items:
        sys.exit(1)
    if split in ("dev", "held"):
        (OUT / (split + "-ir.json")).write_text(json.dumps(items, indent=2) + "\n")
