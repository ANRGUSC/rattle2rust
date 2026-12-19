"""Check state refinement and run the real source and Rust port together."""

from build import ROOT, HERE, source
from pathlib import Path
import hashlib, json, subprocess, sys, tempfile, urllib.request


def run(*args):
    subprocess.run(args, check=True)


def main():
    run("lean", HERE / "Stateful.lean")
    name = "FunctionalInterruptStruct"
    meta = json.loads((ROOT / "espbench/programs.json").read_text())
    row = next(r for r in meta["programs"] if r["path"].endswith("/" + name + ".ino"))
    if len(sys.argv) == 2:
        original = (Path(sys.argv[1]) / row["path"]).read_bytes()
    else:
        url = f'https://raw.githubusercontent.com/{meta["repo"]}/{meta["revision"]}/{row["path"]}'
        original = urllib.request.urlopen(url, timeout=60).read()
    if (
        hashlib.sha1(f"blob {len(original)}\0".encode() + original).hexdigest()
        != row["blob"]
    ):
        raise ValueError("source mismatch")
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        (d / "Arduino.h").touch()
        (d / "source.ino").write_bytes(original)
        (d / "host.rs").write_text(source(name) + """
extern "C" { fn io(op:u32,a:u32,b:u32)->u32; }
fn device(op:u32,a:u32,b:u32)->u32 {unsafe{io(op,a,b)}}
#[no_mangle]
pub extern "C" fn dispatch(state:&mut [u32;128],event:u32,arg:u32){
    program(state,event,arg,device);
}
""")
        run(
            "rustc",
            "+1.90.0",
            "--edition=2021",
            "--crate-type=staticlib",
            "-Cpanic=abort",
            "-Coverflow-checks=yes",
            "-O",
            d / "host.rs",
            "-o",
            d / "libport.a",
        )
        run(
            "g++",
            "-std=c++17",
            "-I",
            d,
            "-O2",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            HERE / "differential.cpp",
            d / "libport.a",
            "-ldl",
            "-lpthread",
            "-o",
            d / "test",
        )
        run(d / "test")


if __name__ == "__main__":
    main()
