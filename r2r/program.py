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


def export_c(lib, folder, target):
    """Build the firmware library independently of the replay driver."""
    bridge = folder / "device.rs"
    bridge.write_text("""#![no_std]
extern crate program;
extern "C" {
    fn r2r_device(op:u32,a:u32,b:u32)->u32;
    fn abort()->!;
}
fn device(op:u32,a:u32,b:u32)->u32 {
    // The linked device provider implements this synchronous C callback.
    unsafe {r2r_device(op,a,b)}
}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo)->! {unsafe {abort()}}
#[no_mangle]
pub extern "C" fn r2r_event(state:&mut [u32;128],event:u32,arg:u32){
    program::program(state,event,arg,device);
}
""")
    archive = folder / ("libprogram_" + target + ".a")
    command(
        [
            "rustc",
            "+1.90.0",
            "--edition=2021",
            "--crate-type=staticlib",
            "-Copt-level=s",
            "-Cpanic=abort",
            "-Clto=fat",
            "--target=riscv" + target[2:] + "-unknown-none-elf",
            "--extern",
            "program=" + str(lib),
            bridge,
            "-o",
            archive,
        ]
    )
    return archive
