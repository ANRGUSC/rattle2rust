"""Opt-in compatible-syntax backend for stateful Rattle functions."""

import re
from .front import demand
from .grammar import grammar
from .build import command


def lower(src, folder):
    # Rust and Rattle share this spelling. Keep the scalar proof path separate.
    clean = re.sub(r"//[^\n]*", "", src)
    demand(
        not re.search(
            r"[^a-zA-Z0-9_\s.,:;{}()\[\]+*/%=!<>&|^~-]|/\*|!\s*[({\[]|\b(?:extern|unsafe|mod|use|static|asm|std|core|include|macro_rules)\b|::",
            clean,
        ),
        "outside the program subset",
    )
    demand(re.search(r"\bpub\s+fn\s+program\s*\(", clean), "missing program function")
    demand(not re.search(r"\bfn\s+io\b", clean), "io is supplied by the caller")
    grammar(src, folder / "grammar")
    return (
        """#![no_std]
#![forbid(unsafe_code)]
pub type Device = fn(u32,u32,u32)->u32;
"""
        + src
        + """
const _: fn(&mut [u32],u32,u32,Device) = program;
"""
    )


def compile_program(src, folder, target):
    return compile_lowered(lower(src, folder), folder, target)


def compile_lowered(text, folder, target):
    folder.mkdir(exist_ok=True, parents=True)
    demand(target in ("rv32im", "rv32imc"), "RV32 only")
    p = folder / "program.rs"
    p.write_text(text)
    lib = folder / ("libprogram_" + target + ".rlib")
    command(
        [
            "rustc",
            "+1.90.0",
            "--edition=2021",
            "--crate-type=rlib",
            "--crate-name=program",
            "-Cpanic=abort",
            "-Coverflow-checks=yes",
            "-Copt-level=2",
            "--target=riscv" + target[2:] + "-unknown-none-elf",
            p,
            "-o",
            lib,
        ]
    )
    return lib
