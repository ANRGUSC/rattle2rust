"""Build a linked ESP32-C3 fixture from the Rattle meter core."""
from pathlib import Path
import os
import subprocess
import sys
from lower import lower

HERE = Path(__file__).resolve().parent
# First cross the 32-bit boundary, then exercise invalid inputs and the
# maximum valid measurement. A separate near-limit image tests saturation.
NORMAL = (2**32 - 10, [(0,0,1),(1,2,5),(2000,3000,1000),
    (25000,25000,1000),(25001,1,1),(1,25001,1),(1,1,0),(1,1,1001),
    (0,0,1000),(7500,8000,997)])
NEAR_LIMIT = (2**64 - 30, [(1,2,5),(1,3,5),(0,0,1),(25000,25000,1000)])
def build(out, near=False, relocated=False, live=False):
    out.mkdir(parents=True,exist_ok=True)
    start,readings = NEAR_LIMIT if near else NORMAL
    (out/"kernel.rs").write_text(lower((HERE/"meter.rt").read_bytes()))
    (out/"firmware.rs").write_bytes((HERE/("live.rs" if live else "firmware.rs")).read_bytes())
    (out/"readings.rs").write_text(f"const START:u64 = {start};\nconst READINGS:&[(u32,u32,u32)] = &{readings};\n")
    rustc=os.environ.get("RUSTC","rustc")
    version=subprocess.check_output([rustc,"--version"],text=True).strip()
    if version!="rustc 1.97.0 (2d8144b78 2026-07-07)":
        raise ValueError(version)
    args=[rustc,"--target","riscv32imc-unknown-none-elf","-C","opt-level=2","-C","panic=abort","--edition","2024"]
    if os.environ.get("RUST_SYSROOT"):
        args.extend(["--sysroot",os.environ["RUST_SYSROOT"]])
    subprocess.run([*args,"--crate-type","lib","--emit=obj","kernel.rs","-o","kernel.o"],cwd=out,check=True)
    layout=HERE.parent/("antt-c3-example/relocated.ld" if relocated else "antt-c3-caller/layout.ld")
    subprocess.run([*args,"--crate-type","bin","-C",f"linker={os.environ.get('LLD','ld.lld')}",
      "-C",f"link-arg=-T{layout}","-C","link-arg=--no-relax","-C","link-arg=kernel.o","firmware.rs","-o","firmware.elf"],cwd=out,check=True)
    return start,readings
if __name__=="__main__":
    build(Path(sys.argv[1]).resolve(),"--near" in sys.argv,"--relocated" in sys.argv,"--live" in sys.argv)
