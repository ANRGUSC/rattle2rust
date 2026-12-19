"""Paired dynamic RV instruction counts and median warmed native loop time."""

from r2r.build import *
from r2r.front import parse
from r2r.proof import ROOT
import statistics, unicorn as u
from unicorn.riscv_const import UC_RISCV_REG_RA as RA, UC_RISCV_REG_X10 as A


def count(elf, cases):
    addr, raw = code(elf)
    vm = u.Uc(u.UC_ARCH_RISCV, u.UC_MODE_RISCV32)
    vm.mem_map(addr, 4096)
    vm.mem_map(65536, 4096)
    vm.mem_write(addr, raw)
    total = [0]

    def hit(*args):
        total[0] += 1

    vm.hook_add(u.UC_HOOK_CODE, hit)
    for row, want in cases:
        vm.reg_write(RA, 65536)
        for i, x in enumerate(row):
            vm.reg_write(A + i, x)
        vm.emu_start(addr, 65536, count=200)
        demand(vm.reg_read(A) == want, "baseline mismatch")
    return total[0] / len(cases)


def native(folder, obj, name, cases):
    rows = ", ".join(
        "{" + ",".join(str(x) + "u" for x in row) + "}" for row, _ in cases
    )
    n = len(cases[0][0])
    src = folder / "harness.c"
    src.write_text(f"""
typedef unsigned U;
extern U {name}({','.join(['U']*n)});
static U data[][3]={{{rows}}};
U trial(void) {{
 U out=0;
 for (unsigned j=0;j<10000;j++) for (unsigned i=0;i<{len(cases)};i++)
    out+={name}({','.join(f'data[i][{j}]' for j in range(n))});
 return out;
}}
""")
    so = folder / (name + obj.stem + ".so")
    command(["gcc", "-O2", "-shared", "-fPIC", "-Wl,-Bsymbolic", src, obj, "-o", so])
    fn = ctypes.CDLL(str(so.resolve())).trial
    fn.restype = ctypes.c_uint32
    expected = sum(v for _, v in cases) * 10000 % M
    samples = []
    for i in range(12):
        t = time.perf_counter_ns()
        v = fn()
        dt = time.perf_counter_ns() - t
        demand(v == expected, "native checksum")
        if i:
            samples.append(dt / 10000 / len(cases))
    return statistics.median(samples)


def main():
    os.chdir(ROOT)
    folder = Path("build/compare")
    folder.mkdir(exist_ok=True, parents=True)
    fs = [
        parse(Path(f"examples/{n}.rt").read_text())[0]
        for n in ["max", "mac", "bounded", "packet", "fir"]
    ]
    prog = folder / "generated.rs"
    prog.write_text(rust(fs))
    results = []
    for target in ("host", "rv32im", "rv32imc"):
        for mode in ("generated", "handRust", "C"):
            obj = folder / (mode + ".o")
            if mode == "C":
                extra = (
                    ["-fPIC"]
                    if target == "host"
                    else [
                        "--target=riscv32-unknown-elf",
                        "-march=" + target,
                        "-mabi=ilp32",
                    ]
                )
                command(
                    [
                        os.getenv("CLANG", "clang-19"),
                        *extra,
                        "-ffreestanding",
                        "-ffunction-sections",
                        "-Os",
                        "-c",
                        "baselines/kernels.c",
                        "-o",
                        obj,
                    ]
                )
            else:
                compile_rs(
                    prog if mode == "generated" else Path("baselines/kernels.rs"),
                    obj,
                    target,
                )
            for f in fs:
                name = ("r2r_" if mode == "generated" else "") + f.name
                cases = vectors(f)
                row = dict(
                    name=f.name, implementation=mode, target=target, inputs=len(cases)
                )
                if target == "host":
                    row["median_ns_with_loop"] = native(folder, obj, name, cases)
                else:
                    elf = folder / f"{mode}_{name}_{target}.elf"
                    link(obj, elf, name, target)
                    row["text_bytes"] = len(code(elf)[1])
                    row["mean_instructions"] = count(elf, cases)
                results.append(row)
    Path("results/compare.json").write_text(json.dumps(results, indent=1) + "\n")


if __name__ == "__main__":
    main()
