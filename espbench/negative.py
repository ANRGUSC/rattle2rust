"""Mutations must compile, then fail at the expected trace boundary."""

from replay import ROOT, prepare, lower, compile_lowered, command, subprocess, demand


def reject(name, old, new, status):
    folder, _ = prepare(name)
    src = (ROOT / "ports" / (name + ".rt")).read_text()
    demand(src.count(old) == 1, "mutation no longer unique")
    mutant = src.replace(old, new)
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
        subprocess.run(["qemu-riscv32", folder2 / "test"], timeout=10).returncode
        == status,
        "expected operation mismatch",
    )
    print("Rejected", name, old, "->", new or "omitted")


reject("AnalogRead", "io(2,100,0)", "io(2,101,0)", 12)
reject("ESP_NOW_Broadcast_Slave", "        io(2,100,0);", "", 13)
reject("ESP_NOW_Broadcast_Master", "io(285,seq,32)", "io(285,seq,31)", 12)
reject("ESP_NOW_Serial", "io(290,io(254,0,0),0)", "io(290,io(254,0,0) ^ 1,0)", 12)
