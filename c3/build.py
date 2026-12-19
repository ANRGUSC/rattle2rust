"""Build separate ESP32-C3 images. No serial access or flashing."""

import argparse, hashlib, json, shutil, subprocess, sys
from pathlib import Path
from elftools.elf.elffile import ELFFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from r2r.program import compile_program, export_c

DEV = ("AnalogRead", "RepeatTimer", "WireScan", "StartCounter")
HELD = (
    "FunctionalInterruptStruct",
    "FunctionalInterrupt",
    "GPIOInterrupt",
    "LEDCSingleChannel",
    "LEDCSoftwareFade",
    "LEDCFade",
    "SigmaDelta",
    "ledcWrite_RGB",
    "ledcFrequency",
)
TARGET = "esp32:esp32:esp32c3"


def source(name):
    if name not in DEV + HELD:
        raise ValueError(name)
    folder = ROOT / "espbench" / ("ports" if name in DEV else "held")
    results = (folder.parent if name in DEV else folder) / "results.json"
    report = next(r for r in json.loads(results.read_text()) if r["sketch"] == name)
    data = (folder / (name + ".rt")).read_bytes()
    if (
        hashlib.sha256(data).hexdigest() != report["port"]
        or report["rv32imc"] != "pass"
    ):
        raise ValueError("not the replayed source")
    return data.decode()


def build(name, loopback=False):
    if loopback and name != "FunctionalInterruptStruct":
        raise ValueError("loopback requires the two-button port")
    out = ROOT / "build/c3" / ("loopback" if loopback else name)
    out.mkdir(exist_ok=True, parents=True)
    lib = export_c(compile_program(source(name), out, "rv32imc"), out, "rv32imc")
    sketch = out / "firmware"
    sketch.mkdir(exist_ok=True)
    (sketch / "firmware.ino").write_text("// setup and loop are in driver.cpp\n")
    for p in [
        HERE / "driver.cpp",
        HERE / "ring.h",
        HERE / "loopback.h",
        ROOT / "espbench/board/rattle.h",
    ]:
        shutil.copy(p, sketch)
    (sketch / "selection.h").write_text(
        ("#define R2R_LOOPBACK 1\n" if loopback else "")
        + f'#define R2R_NAME "{name}"\n'
    )
    subprocess.run(
        [
            "arduino-cli",
            "compile",
            "--jobs",
            "4",
            "-b",
            TARGET,
            "--build-property",
            f'build.extra_libs="{lib}"',
            "--output-dir",
            out / "images",
            sketch,
        ],
        check=True,
    )
    elf = out / "images/firmware.ino.elf"
    with elf.open("rb") as f:
        image = ELFFile(f)
        if image.elfclass != 32 or image["e_machine"] != "EM_RISCV":
            raise ValueError("wrong target")
        syms = image.get_section_by_name(".symtab")
        for sym in ("r2r_event", "r2r_device", "app_main"):
            if not any(
                s["st_shndx"] != "SHN_UNDEF" for s in syms.get_symbol_by_name(sym) or []
            ):
                raise ValueError(sym)
    binary = elf.with_suffix(".bin")
    manifest = {
        "loopback": loopback,
        "program": name,
        "target": TARGET,
        "bytes": binary.stat().st_size,
        "sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
    }
    (out / "image.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(manifest, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*")
    parser.add_argument("--loopback", action="store_true")
    args = parser.parse_args()
    for name in args.programs or (
        ("FunctionalInterruptStruct",) if args.loopback else DEV + HELD
    ):
        build(name, args.loopback)
