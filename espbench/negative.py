"""Check that a compiled, valid Rattle port with the wrong delay fails replay."""

from replay import ROOT, prepare, lower, compile_lowered, command, subprocess, demand

folder, _ = prepare("AnalogRead")
src = (ROOT / "ports/AnalogRead.rt").read_text()
mutant = src.replace("io(2,100,0)", "io(2,101,0)")
demand(mutant != src, "delay mutation no longer matches")
folder2 = folder / "negative"
folder2.mkdir(exist_ok=True)
for fname in ("events.bin", "replay.rs"):
    (folder2 / fname).write_bytes((folder / fname).read_bytes())
lib = compile_lowered(lower(mutant, folder2), folder2, "rv32imc")
command(
    [
        "rustc",
        "+1.90.0",
        "--edition=2021",
        "--target=riscv32imc-unknown-none-elf",
        "-Cpanic=abort",
        "-Copt-level=2",
        "--extern",
        "program=" + str(lib),
        "replay.rs",
        "-o",
        "test",
    ],
    cwd=folder2,
)
demand(
    subprocess.run(["qemu-riscv32", folder2 / "test"], timeout=10).returncode == 12,
    "expected operation mismatch",
)
print("Rejected the altered sample delay")
