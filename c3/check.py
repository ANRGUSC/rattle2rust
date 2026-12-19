"""Check state refinement and run the real source and Rust port together."""

from build import ROOT, HERE, source
from bench import EXPECTED
from pathlib import Path
import os, hashlib, json, subprocess, sys, tempfile, urllib.request


def run(*args):
    subprocess.run(args, check=True)


def compare(name, expected):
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
        (d / "Preferences.h").touch()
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
            "-DDELTA=" + str(int(name == "SigmaDelta")),
            HERE
            / (
                "outputs.cpp"
                if expected
                else "counter.cpp" if name == "StartCounter" else "differential.cpp"
            ),
            d / "libport.a",
            "-ldl",
            "-lpthread",
            "-o",
            d / "test",
        )
        if expected:
            actual = subprocess.check_output([d / "test"], text=True).splitlines()
            if actual != expected + [expected[0]]:
                raise ValueError("Lean orbit mismatch: " + name)
            print(name, len(expected), "distinct states and wraparound passed")
        else:
            run(d / "test")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for stem in [
            "Stateful",
            "Outputs",
            "History",
            "Preemption",
            "Accounting",
            "Persistence",
        ]:
            subprocess.run(
                ["lean", "-o", Path(tmp) / (stem + ".olean"), stem + ".lean"],
                cwd=HERE,
                env=env,
                check=True,
            )
        transcript = subprocess.check_output(
            ["lean", "--run", "Stimulus.lean"], env=env, cwd=HERE, text=True
        ).splitlines()
        if transcript != EXPECTED:
            raise ValueError("UART oracle differs from Lean reference")
        table = subprocess.check_output(
            ["lean", "--run", "Table.lean"], env=env, cwd=HERE, text=True
        ).splitlines()
        if len(table) != 460:
            raise ValueError("wrong orbit lengths")
    compare("FunctionalInterruptStruct", None)
    compare("StartCounter", None)
    compare("LEDCSingleChannel", table[:102])
    compare("LEDCSoftwareFade", table[102:204])
    compare("SigmaDelta", table[204:])


if __name__ == "__main__":
    main()
