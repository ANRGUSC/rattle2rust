"""Compile, link, and run exact task bytes with two independent RV32 engines."""

import json, subprocess, random, shutil, hashlib, os, time, ctypes
from pathlib import Path
from functools import lru_cache
from elftools.elf.elffile import ELFFile
from .rust import rust
from .semantics import validate, allowed, run
from .front import demand, M, U, B


def command(args, cwd=None, timeout=90):
    p = subprocess.run(
        list(map(str, args)), cwd=cwd, text=True, capture_output=True, timeout=timeout
    )
    if p.returncode:
        raise ValueError(
            (p.stdout + p.stderr)[-3500:] or f"{args[0]} exited {p.returncode}"
        )
    return p.stdout


@lru_cache
def lld():
    return (
        Path(command(["rustc", "--print", "sysroot"]).strip())
        / "lib/rustlib"
        / command(["rustc", "-vV"]).split("host: ")[1].splitlines()[0]
        / "bin/rust-lld"
    )


def compile_rs(src, obj, target):
    args = [
        "rustc",
        "--edition=2021",
        "--crate-type=lib",
        "-Copt-level=s",
        "-Cpanic=abort",
        "-Coverflow-checks=yes",
        "--error-format=json",
        src,
    ]
    if target == "host":
        args += ["--emit=obj", "-Crelocation-model=pic"]
    else:
        args += ["--emit=obj", "--target", "riscv" + target[2:] + "-unknown-none-elf"]
    command(args + ["-o", obj])


def link(obj, elf, name, target):
    addr = "0x42010000" if target.endswith("c") else "0x80010000"
    ld = elf.with_suffix(".ld")
    ld.write_text(
        "PHDRS { rx PT_LOAD FLAGS(5); }\nSECTIONS { . = "
        + addr
        + "; .text : { *(.text .text.*) } :rx /DISCARD/ : { *(.comment .note* .eh_frame .riscv.attributes) } }"
    )
    command(
        [
            lld(),
            "-flavor",
            "gnu",
            "-m",
            "elf32lriscv",
            "--gc-sections",
            "--build-id=none",
            "-T",
            ld,
            "-e",
            name,
            obj,
            "-o",
            elf,
        ]
    )


def code(elf):
    with elf.open("rb") as file:
        e = ELFFile(file)
        s = e.get_section_by_name(".text")
        demand(s["sh_addr"] == e.header["e_entry"], "non-leaf entry")
        demand(
            not any(
                section["sh_flags"] & 2
                and section["sh_size"]
                and section.name != ".text"
                for section in e.iter_sections()
            ),
            "leaf emulation requires a self-contained .text section",
        )
        return s["sh_addr"], s.data()


def build(fs, folder, target, source=None):
    folder.mkdir(parents=True, exist_ok=True)
    src = folder / "program.rs"
    src.write_text(source if source is not None else rust(fs))
    obj = folder / (target + ".o")
    compile_rs(src, obj, target)
    if target == "host":
        so = folder / "host.so"
        command(["gcc", "-shared", obj, "-o", so])
        return so
    files = {}
    for f in fs:
        elf = folder / (f.name + "_" + target + ".elf")
        link(obj, elf, "r2r_" + f.name, target)
        files[f.name] = elf
    return files


def vectors(f, n=64):
    rng = random.Random(9123)
    witness = validate(f)
    vals = [tuple(witness.values())]
    edges = [
        0,
        1,
        2,
        31,
        32,
        255,
        256,
        4095,
        4096,
        65535,
        2**31 - 1,
        2**31,
        M - 2,
        M - 1,
    ]
    for i in range(n * 5):
        row = tuple(
            (
                rng.randrange(2)
                if t == B
                else (
                    edges[(i + j * (1 + i // len(edges))) % len(edges)]
                    if i < 2 * len(edges)
                    else rng.randrange(M if i % 2 else 4096)
                )
            )
            for j, t in enumerate(f.args.values())
        )
        if row not in vals and allowed(f, dict(zip(f.args, row))):
            vals.append(row)
        if len(vals) >= n:
            break
    return [(r, int(run(f.body, dict(zip(f.args, r))))) for r in vals]


def emulate(elf, cases):
    import unicorn as u
    from unicorn.riscv_const import (
        UC_RISCV_REG_X10 as A,
        UC_RISCV_REG_RA as RA,
        UC_RISCV_REG_PC as PC,
        UC_RISCV_REG_SP as SP,
    )

    addr, raw = code(elf)
    cpu = u.Uc(u.UC_ARCH_RISCV, u.UC_MODE_RISCV32)
    cpu.mem_map(addr, (len(raw) + 4095) & -4096, u.UC_PROT_READ | u.UC_PROT_EXEC)
    cpu.mem_write(addr, raw)
    cpu.mem_map(0x20000, 65536)
    cpu.mem_map(0x10000, 4096)
    for row, want in cases:
        cpu.reg_write(RA, 0x10000)
        cpu.reg_write(SP, 0x30000)
        for i, x in enumerate(row):
            cpu.reg_write(A + i, int(x))
        cpu.emu_start(addr, 0x10000, count=5000)
        got = cpu.reg_read(A)
        demand(
            cpu.reg_read(PC) == 0x10000 and got == want and cpu.reg_read(SP) == 0x30000,
            f"RV mismatch {row}: {got} expected {want}",
        )
    return len(cases)


def qemu(elf, cases, target):
    # The runner embeds the same bytes at the same address, with an exit syscall.
    addr, raw = code(elf)
    src = elf.with_suffix(".S")
    obj = elf.with_suffix(".o")
    exe = elf.with_suffix(".qemu")
    asm = [
        ".text",
        ".global _start",
        "testee:",
        ".byte " + ",".join(map(str, raw)),
        ".balign 4",
        "_start:",
    ]
    for row, want in cases:
        asm.extend(f"li a{i}, {int(x)}" for i, x in enumerate(row))
        asm += [
            "call testee",
            f"li t1, {want}",
            "beq a0,t1,1f",
            "li a0,1",
            "li a7,93",
            "ecall",
            "1:",
        ]
    src.write_text("\n".join(asm + ["li a0,0", "li a7,93", "ecall", ""]))
    command(
        [
            os.getenv("CLANG", "clang-19"),
            "--target=riscv32-unknown-elf",
            "-march=" + target,
            "-mabi=ilp32",
            "-c",
            src,
            "-o",
            obj,
        ]
    )
    command(
        [
            lld(),
            "-flavor",
            "gnu",
            "-m",
            "elf32lriscv",
            "--no-relax",
            "-Ttext",
            hex(addr),
            "-e",
            "_start",
            obj,
            "-o",
            exe,
        ]
    )
    with exe.open("rb") as fp:
        section = ELFFile(fp).get_section_by_name(".text")
        demand(
            section.data().startswith(raw) and section["sh_addr"] == addr,
            "QEMU byte drift",
        )
    command(["qemu-riscv32", exe], timeout=10)
    return len(cases)
