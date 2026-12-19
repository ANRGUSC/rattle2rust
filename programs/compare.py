"""Replay all original traces with Lean and the RV32 Rust binaries, including state."""

import resource
import hashlib, json, struct, subprocess, os, sys
from pathlib import Path
from lift import ROOT, cases

sys.path.insert(0, str(ROOT))
from r2r.program import lower, compile_lowered
from r2r.build import command

OUT = ROOT / "build/sem"
HERE = ROOT / "programs"


def check(expansion=None):
    out = OUT if expansion is None else expansion[0]
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != -1 and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    out.mkdir(parents=True, exist_ok=True)
    rows = list(cases()) if expansion is None else expansion[1]
    assert (
        len(rows)
        == len({r["name"] for r in rows})
        == (100 if expansion is None else expansion[2])
    )
    inputs = out / "cases.jsonl"
    inputs.write_text(
        "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)
    )
    env = dict(os.environ, LEAN_PATH=str(out))
    for stem in ["Exec", "Compile", "Concurrent"]:
        subprocess.run(
            ["lean", "-o", out / (stem + ".olean"), "programs/" + stem + ".lean"],
            env=env,
            cwd=ROOT,
            check=True,
        )
    result = subprocess.check_output(
        ["lean", "-s", "524288", "--run", HERE / "Run.lean", inputs, str(len(rows))],
        env=env,
        cwd=ROOT,
        text=True,
    )
    (out / "lean.log").write_text(result)
    template = (ROOT / "espbench/replay.rs").read_text()
    needle = "program::program(&mut s,event,arg,device);"
    assert template.count(needle) == 1
    template = template.replace(
        needle,
        needle + """
        let mut n:usize=1;
        unsafe {asm!("ecall",inlateout("a0") n,in("a1") s.as_ptr(),in("a2") 512usize,in("a7") 64usize);}
        if n!=512 {exit(14)}
 """,
    )
    logs = result.splitlines()
    assert len(logs) == len(rows)
    allrows = []
    for r, line in zip(rows, logs):
        flag, name, pos, rest = line.split(" ", 3)
        assert (flag, name, int(pos)) == ("PASS", r["name"], len(r["trace"]))
        folder = out / name
        folder.mkdir(exist_ok=True)
        (folder / "replay.rs").write_text(template)
        (folder / "events.bin").write_bytes(
            b"".join(struct.pack("<4I", *v) for v in r["trace"])
        )
        frames = json.loads(rest)
        expected = b"".join(struct.pack("<128I", *frame) for frame in frames)
        assert len(frames) == sum(row[0] == 0 for row in r["trace"])
        if expansion is None:
            (path,) = list((ROOT / "espbench").glob("*/" + name + ".rt"))
        else:
            path = folder / "program.rt"
            if any(
                frame != (pc if isinstance(pc, list) else [pc] + [0] * 127)
                for frame, pc in zip(frames, r["expected"], strict=True)
            ):
                raise ValueError(name + " C++ graph edge mismatch")
        code = lower(path.read_text(), folder)
        for arch in ("rv32imc", "rv32im"):
            lib = compile_lowered(code, folder, arch)
            command(
                [
                    "rustc",
                    "+1.90.0",
                    "--edition=2021",
                    "--target=riscv" + arch[2:] + "-unknown-none-elf",
                    "-Copt-level=2",
                    "-Cpanic=abort",
                    "--extern",
                    "program=" + str(lib),
                    "replay.rs",
                    "-o",
                    arch,
                ],
                cwd=folder,
            )
            actual = subprocess.check_output(
                ["qemu-riscv32", folder / arch], timeout=15
            )
            if actual != expected:
                raise ValueError((name, arch, len(actual), len(expected)))
        allrows.append(
            dict(
                name=name,
                events=len(frames),
                calls=int(pos) - len(frames),
                state_sha256=hashlib.sha256(expected).hexdigest(),
            )
        )
        print(name, len(frames), flush=True)
        (out / "states.json").write_text(json.dumps(allrows, indent=2) + "\n")
    (out / "states.json").write_text(json.dumps(allrows, indent=2) + "\n")


if __name__ == "__main__":
    check()
