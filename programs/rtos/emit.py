"""Bind the complete Rattle handler and optimized C++ producer guards to Lean."""

from pathlib import Path
import sys, hashlib, os, subprocess, json, re

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from button import term, lift


def emit():
    d = HERE.parents[1] / "build/rtos"
    d.mkdir(exist_ok=True, parents=True)
    entry = json.loads((HERE.parent / "frozen.json").read_bytes())["programs"][22]
    raw = (Path(os.environ["ARDUINO_CORE"]) / entry["path"]).read_bytes()
    if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != entry["blob"]:
        raise ValueError("source")
    (d / "source.ino").write_bytes(raw)
    path = d / "input.ll"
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
            HERE.parent / "finite/queue.cpp",
            "-o",
            path,
        ],
        check=True,
    )
    (body,) = re.findall(
        r"^define [^\n]*void @_Z18TaskReadFromSerialPv\([^\n]*\{\n(.*?)^\}",
        path.read_text(),
        re.M | re.S,
    )
    lines = [
        line.partition(";")[0].strip() for line in body.splitlines() if line.strip()
    ]
    at = lines.index("4:")
    if (
        lines[at + 1]
        != "%5 = tail call i32 @operation(i32 noundef 822, i32 noundef 0, i32 noundef 0) #5"
    ):
        raise ValueError("availability")

    def capture(pattern, line):
        m = re.fullmatch(pattern, line)
        if not m:
            raise ValueError(line)
        return int(m[1])

    bits = capture(r"%6 = trunc i32 %5 to i(\d+)", lines[at + 2])
    mask = capture(r"%7 = and i32 %5, (\d+)", lines[at + 3])
    if lines[at + 4 : at + 6] != [
        "%8 = icmp eq i32 %7, 0",
        "br i1 %8, label %48, label %9",
    ]:
        raise ValueError("branch")
    sleep = capture(
        r"%49 = tail call i32 @operation\(i32 noundef 2, i32 noundef (\d+), i32 noundef 0\) #5",
        lines[lines.index("48:") + 1],
    )
    if lines[lines.index("48:") + 2] != "br label %12" or not lines[
        lines.index("12:") + 1
    ].startswith("br label %4,"):
        raise ValueError("back edge")
    cap = capture(
        r"%18 = tail call i8 @llvm.umin.i8\(i8 %6, i8 (\d+)\)",
        lines[lines.index("17:") + 1],
    )
    port = lift((HERE.parent / "apps/Queue.rt").read_bytes())
    print("import Exec\nopen Embedded\nnamespace QueueBridge")
    print(
        "-- TaskReadFromSerial optimized LLVM SHA256",
        hashlib.sha256(body.encode()).hexdigest(),
    )
    print(f"def idle (n : Nat) : Bool := (n &&& {mask}) == 0")
    print(f"def payload (n : Nat) := min (n % (2^{bits})) {cap}")
    print(f"def delayMs : Nat := {sleep}")
    print(
        'def port : Case := { name := "Queue", trace := #[], slots := '
        + str(port["slots"])
        + ", body :=\n  "
        + term(port["body"]).replace(" (.seq ", "\n  (.seq ")
        + " }"
    )
    print("end QueueBridge")


if __name__ == "__main__":
    emit()
