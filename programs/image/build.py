"""Grammar check the shared Rattle step, then build both replay engines."""

from collect import *

sys.path[:0] = [str(ROOT), str(HERE.parent)]
from r2r.program import lower, compile_lowered
from lift import lift


def build_step():
    src = (HERE / "Step.rt").read_bytes()
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "step.json").write_text(json.dumps(lift(src), separators=(",", ":")))
    code = lower(src.decode(), OUT)
    for arch in ("rv32im", "rv32imc"):
        lib = compile_lowered(code, OUT, arch)
        subprocess.run(
            [
                "rustc",
                "+1.90.0",
                "--edition=2021",
                "--target=riscv" + arch[2:] + "-unknown-none-elf",
                "-Copt-level=2",
                "-Cpanic=abort",
                "--extern",
                "program=" + str(lib),
                HERE / "replay.rs",
                "-o",
                OUT / arch,
            ],
            check=True,
        )


if __name__ == "__main__":
    build_step()
