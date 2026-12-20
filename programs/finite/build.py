from explore import HERE, ROOT, TOUCH, cpp
import sys, subprocess, json
from pathlib import Path

sys.path.insert(0, str(ROOT))
from r2r.program import compile_program

OUT = ROOT / "build/finite"


def build(sdk):
    for row in json.loads((HERE / "results.json").read_text()):
        name = row["name"]
        print(name, flush=True)
        d = OUT / name
        d.mkdir(exist_ok=True, parents=True)
        src = cpp(d, name, sdk)
        compile_program(src.decode(), d, "rv32im")
        subprocess.run(
            ["bash", HERE / "build.sh", d, str(int(name in TOUCH))], check=True
        )


if __name__ == "__main__":
    build(Path(sys.argv[1]))
