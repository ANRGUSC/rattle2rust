"""Build a C3 self-test and its negative control. No serial or physical writes."""

from pack import HERE, OUT, pack
import json, hashlib, os, subprocess, tempfile
from pathlib import Path


def verify(log, negative=False, n=200):
    if any(
        x in log
        for x in ("panic", "assert failed", "Guru Meditation", "abort()", "ERROR")
    ):
        raise ValueError(log[-500:])
    expected = [f"R2R begin {n}"] + (
        ["R2R image 0 3"]
        if negative
        else [f"R2R image {i} 0" for i in range(n)] + [f"R2R pass {n}"]
    )
    rows = [l for l in log.splitlines() if l.startswith("R2R ")]
    if rows != expected:
        raise ValueError((len(rows), log[-500:]))
    return rows


def test(negative, ready):
    folder = OUT.parent / (
        ("c3-mutant" if negative else "c3bank") + ("-ready" if ready else "")
    )
    folder.mkdir(exist_ok=True)
    os.chdir(folder)
    pack(negative, ready)
    for step in ("link", "flash"):
        subprocess.run(["bash", HERE / (step + ".sh")], check=True)
    flash = Path("flash.bin").read_bytes()
    if len(flash) != 4194304:
        raise ValueError(len(flash))
    with tempfile.TemporaryDirectory() as temp:
        copy = Path(temp) / "flash.bin"
        copy.write_bytes(flash)
        cmd = [
            "qemu-system-riscv32",
            "-M",
            "esp32c3",
            "-nographic",
            "-nic",
            "none",
            "-icount",
            "shift=1,align=off,sleep=off",
            "-drive",
            f"file={copy},if=mtd,format=raw",
        ]
        with subprocess.Popen(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        ) as child:
            try:
                data, _ = child.communicate(timeout=8 if negative else 25)
                raise ValueError(data[-500:])
            except subprocess.TimeoutExpired:
                child.terminate()
                data, _ = child.communicate(timeout=5)
    text = data.decode(errors="replace")
    Path("uart.log").write_text(text)
    rows = verify(text, negative, 100 if ready else 200)
    return dict(
        mutated=negative,
        bank_sha256=hashlib.sha256(Path("bank.bin").read_bytes()).hexdigest(),
        flash_sha256=hashlib.sha256(flash).hexdigest(),
        app_bytes=Path("app.bin").stat().st_size,
        uart=rows,
    )


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--ready", action="store_true")
    ready = p.parse_args().ready
    result = [test(True, ready), test(False, ready)]
    Path("results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result[-1]["uart"][-1])
