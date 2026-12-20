"""Check the actual preprocessed source spelling, optimized LLVM calls and lifted Rattle."""

import hashlib, json, os, re, sys, subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from button import term, lift

PROGRAMS = {
    "TouchRead": (
        56,
        [".beginPort 115200", ".delay 1000", ".touchBanner"],
        [".touchValue", ".delay 1000"],
    ),
    "SimpleNode": (
        26,
        [".beginPort 115200", ".threadStart true", ".beginCLI", ".networkInfo"],
        [".roleBanner", ".roleValue", ".delay 5000"],
    ),
    "SimpleCLI": (
        50,
        [
            ".beginPort 115200",
            ".threadStart false",
            ".beginCLI",
            ".welcome",
            ".console",
        ],
        [],
    ),
}


def llvm(ir, label):
    (body,) = re.findall(
        r"^define [^\n]*void @_Z"
        + str(len(label))
        + label
        + r"v\(\)[^\n]*\{\n(.*?)^\}",
        ir,
        re.M | re.S,
    )
    ops = []
    lines = body.strip().splitlines()
    if lines.pop().strip() != "ret void":
        raise ValueError(label)
    for i, line in enumerate(lines, 1):
        m = re.fullmatch(
            r"%(\d+) = tail call i32 @operation\(i32 noundef (\d+), i32 noundef (%?\d+), i32 noundef 0\) #\d+",
            line.strip(),
        )
        if not m or int(m[1]) != i:
            raise ValueError(line)
        if m[3][0] == "%":
            j = int(m[3][1:]) - 1
            if not 0 <= j < len(ops):
                raise ValueError("forward SSA use")
            v = f".result {j}"
        else:
            v = ".const " + m[3]
        ops.append(f"({m[2]},{v})")
    return "[" + ",".join(ops) + "]"


def emit(name):
    i, setup, loop = PROGRAMS[name]
    base = HERE.parents[1] / "build/straight" / name
    base.mkdir(parents=True, exist_ok=True)
    row = json.loads((HERE.parent / "frozen.json").read_bytes())["programs"][i - 1]
    data = (Path(os.environ["ARDUINO_CORE"]) / row["path"]).read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != row["blob"]:
        raise ValueError(name)
    (base / "source.ino").write_bytes(data)
    for h in re.findall(r'#include [<"]([\w.-]+\.h)[>"]', data.decode()):
        (base / h).write_bytes(b"")
    cpp = subprocess.check_output(
        ["g++", "-E", "-P", "-nostdinc", "-x", "c++", "-I.", "source.ino"],
        cwd=base,
        text=True,
    )
    ir = subprocess.check_output(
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
            base,
            "-DTOUCH=" + str(int(name.startswith("Touch"))),
            HERE.parent / "finite/abi.cpp",
            "-o",
            "-",
        ],
        text=True,
    )
    src = (
        HERE.parent / ("touch" if name.startswith("Touch") else "apps") / (name + ".rt")
    )
    body = lift(src.read_bytes())
    print("import Model\nopen Embedded Straight\nnamespace " + name)
    print("set_option maxRecDepth 8192\nset_option maxHeartbeats 5000000")
    print("-- Git blob", row["blob"])
    print(
        "def app : Program := {\n  setup := ["
        + ",".join(setup)
        + "], loop := ["
        + ",".join(loop)
        + "],"
    )
    print(
        "  port := { name := "
        + json.dumps(name)
        + ", slots := "
        + str(body["slots"])
        + ", trace := #[], body :="
    )
    print("    " + term(body["body"]).replace(" (.seq ", "\n    (.seq ") + " } }")
    print(
        'theorem spelling : cpp "setup" app.setup ++ cpp "loop" app.loop =\n  '
        + json.dumps(cpp)
        + " := by decide"
    )
    for label in ("setup", "loop"):
        print(
            f"theorem {label}IR : denotation app.{label} = {llvm(ir,label)} := by decide"
        )
    print("""
theorem step : Equivalent app := by
  rintro ⟨b,r⟩ m
  have ok (i : Nat) : (r i).val < 4294967296 := (r i).isLt
  rw [same]
  cases b <;>
    simp (config := {maxDischargeDepth := 1}) [event,reset,setupIR,loopIR,trace,arg,List.zipIdx,
      app,denotation,ops,advance,dispatch,
      show (Flow.next == Flow.stop) = false from rfl,discard,Functor.mapConst,Functor.map,
      StateT.map,Except.map,execute,eval,applyOp,assign,store,getThe,MonadStateOf.get,
      MonadStateOf.set,call,get,set,MonadState.get,MonadState.set,StateT.get,StateT.set,
      Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,checked,modulus,ok]
    <;> rfl

theorem allHistories (xs : List Input) (m : Array Nat) :
    run app xs m = .ok (expected xs m) := histories app step xs m
#print axioms allHistories""")
    print("end " + name)


if __name__ == "__main__":
    emit(sys.argv[1])
