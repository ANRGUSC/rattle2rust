"""Extract optimized straight-line RV32 LLVM setup bodies from the C++ fixtures.
Reject unsupported instructions, type changes and nonterminal sleep calls.
"""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUTPUT = ROOT / "build/wake"
MANIFEST = json.loads((HERE.parent / "frozen.json").read_bytes())["programs"]


def compile_ir(port):
    (row,) = [r for r in MANIFEST if r["path"].endswith("/" + port + ".ino")]
    data = (Path(os.environ["ARDUINO_CORE"]) / row["path"]).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != row["blob"]:
        raise ValueError(port)
    d = OUTPUT / port
    (d / "driver").mkdir(exist_ok=True, parents=True)
    (d / "driver/rtc_io.h").write_bytes(b"")
    (d / "source.ino").write_bytes(data)
    dest = d / "abi.ll"
    subprocess.run(
        [
            os.environ.get("CLANG", "clang"),
            "-target",
            "riscv32-unknown-elf",
            "-march=rv32im",
            "-mabi=ilp32",
            "-std=c++17",
            "-nostdinc",
            "-fno-exceptions",
            "-fno-jump-tables",
            "-O3",
            "-S",
            "-emit-llvm",
            "-I",
            d,
            HERE / "abi.cpp",
            "-o",
            dest,
        ],
        check=True,
    )
    ir = dest.read_text()
    (body,) = re.findall(
        r"^define [^\n]* void @_Z5setupv\(\)[^\n]*\{\n(.*?)^\}", ir, re.M | re.S
    )
    return body, row["blob"]


def lower(port, body, blob):
    lines = [line.strip() for line in body.strip().splitlines()]
    if (
        not re.fullmatch(r"tail call void @sleep_now\(\) #\d+", lines[-2])
        or lines[-1] != "unreachable"
    ):
        raise ValueError("sleep did not terminate setup")
    code = [
        f"-- {port}.ino blob {blob}, setup IR SHA256 {hashlib.sha256(body.encode()).hexdigest()}",
        f"def llvm{port} (initial r pad : Nat) : Option (Nat × Array Row) :=",
    ]
    regs = {}
    calls = []
    checks = []
    counter = "initial"
    operand = r"(%\d+|-?\d+)"

    def value(s, ty="i32"):
        if s.startswith("%"):
            if regs[s] != ty:
                raise ValueError(s)
            return "v" + s[1:]
        if ty != "i32" or not -(2**31) <= int(s) < 2**32:
            raise ValueError(s)
        return str(int(s) % (2**32))

    for line in lines[:-2]:
        if m := re.fullmatch(
            r"store i32 "
            + operand
            + r", ptr @(bootCount|touchPin), align 4, !tbaa !\d+",
            line,
        ):
            v = value(m[1])
            if m[2] == "bootCount":
                counter = v
            else:
                # touchPin is a non-retained write. Reads are unsupported.
                code.append(f"  let _touchPin := {v}")
            continue
        m = re.fullmatch(r"(%\d+) = (.+)", line)
        if not m or m[1] in regs:
            raise ValueError(line)
        name, op = m.groups()
        ident = "v" + name[1:]
        ty = "i32"
        if m := re.fullmatch(
            r"tail call i32 @operation\(i32 noundef "
            + operand
            + r", i32 noundef "
            + operand
            + r", i32 noundef "
            + operand
            + r"\) #\d+",
            op,
        ):
            tag, a, b = map(value, m.groups())
            rhs = f"reply r pad {tag}"
            calls.append(f"#[{tag},{a},{b},{ident}]")
        elif re.fullmatch(r"load i32, ptr @bootCount, align 4, !tbaa !\d+", op):
            rhs = counter
        elif m := re.fullmatch(r"add nsw i32 " + operand + ", 1", op):
            x = value(m[1])
            checks.append(f"{x} < 2147483647")
            rhs = f"{x} + 1"
        elif m := re.fullmatch(r"add i32 " + operand + ", " + operand, op):
            rhs = f"({value(m[1])} + {value(m[2])}) % 4294967296"
        elif m := re.fullmatch(r"icmp ult i32 " + operand + ", " + operand, op):
            rhs = f"{value(m[1])} < {value(m[2])}"
            ty = "i1"
        elif m := re.fullmatch(
            r"select i1 " + operand + ", i32 " + operand + ", i32 " + operand, op
        ):
            rhs = f"if {value(m[1],'i1')} then {value(m[2])} else {value(m[3])}"
        else:
            raise ValueError(op)
        regs[name] = ty
        lean_type = "Nat" if ty == "i32" else "Prop"
        code.append(f"  let {ident} : {lean_type} := {rhs}")
    calls.append("#[912,0,0,0]")
    if not checks:
        raise ValueError("no signed increment")
    code.append("  if " + " ∧ ".join(checks) + " then")
    code.append(f"    some ({counter}, #[" + ",\n      ".join(calls) + "])")
    code.append("  else none")
    return "\n".join(code)


if __name__ == "__main__":
    print("""import Exec
open Embedded
namespace Wake

def reply (r pad op : Nat) := if op = 901 then r else if op = 903 then pad else 0
""")
    for path in sorted(HERE.glob("*.rt")):
        body, blob = compile_ir(path.stem)
        print(lower(path.stem, body, blob))
        print()
    print("end Wake")
