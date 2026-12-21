#!/usr/bin/env bash
# Linux, Python 3, rustc 1.97.0 with riscv32imc-unknown-none-elf, Lean and lld 4.37.1 bundle, Espressif QEMU.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${RATTLE_DIR:?Set RATTLE_DIR to a checked-out Rattle repository at the pin shown in README.md}"
export RATTLE_DIR=$(cd "$RATTLE_DIR" && pwd)
export RUSTC=${RUSTC:-rustc} LLD=${LLD:-ld.lld} LEAN=${LEAN:-lean} QEMU=${QEMU:-qemu-system-riscv32}
for bin in RUSTC LLD LEAN QEMU; do
    v=${!bin}; v=$(command -v "$v")
    printf -v "$bin" %s "$(realpath "$v")"
done
if [[ $("$RUSTC" --version) != "rustc 1.97.0 (2d8144b78 2026-07-07)" ]]; then
    echo "unexpected rustc version" >&2
    exit 1
fi
"$LEAN" --version | grep -qE 'version 4\.37\.1[ ,]'
"$QEMU" --version | grep -q '9.0.0'
output=$(mktemp -d "${TMPDIR:-/tmp}/rattle-antt-c3.XXXXXX")
printf 'Pilot artifacts: %s\n' "$output"
cp "$here/"{firmware.rs,shape.rs,layout.ld,Caller.lean} "$output"
cd "$output"
python3 - <<'PY'
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

root = Path(os.environ["RATTLE_DIR"])
head = subprocess.check_output(["git","-C",root,"rev-parse","HEAD"], text=True).strip()
if head != "3237c1496bb7566637d2bacf51c67d8c984d4e56":
    raise ValueError("wrong upstream revision")
compiler = root/"rattle/compiler"
path = "backend/codegen/optimizing/passes/simplify/src/walk/memory/copied.rt"
source = (compiler/path).read_bytes()
if sha256(source).hexdigest() != "6781e4bda41dcd54e93dcfd4b15a24e17d4705f7e4dc0091c8c87e066bd1e5a3":
    raise ValueError("original Rattle source changed")
text = source.decode()
start = text.index("fn lower_row(")
end = text.index("\n}", start)+2
f = text[start:end]
clause = "    ensures { result ≤ row }\n"
if f.count(clause) != 1:
    raise ValueError("missing original clause")
if "same_addr(addr, at) && (row as usize) < INSTS && !is_pair(w.out, lower_row(row, is_high))" not in text:
    raise ValueError("missing caller guard")
constants = (compiler/"limits/optimizing/src/lib.rt").read_text()
size = re.search(r"^pub const INSTRUCTIONS: usize = 1 << (\d+);$", constants, re.M)
if size is None or size[1] != "21" or "const INSTS: u32 = 1 << 21;" not in Path("firmware.rs").read_text():
    raise ValueError("upstream limit changed")
Path("lower.rs").write_text(
    "#![no_std]\n#[unsafe(no_mangle)]\n" +
    f.replace("fn lower_row", 'pub extern "C" fn lower_row', 1).replace(clause, "") + "\n"
)
Path("original-clause.txt").write_text(clause.strip() + "\n")
PY
sysroot=()
if [[ -n ${RUST_SYSROOT:-} ]]; then sysroot=(--sysroot "$RUST_SYSROOT"); fi
for source in firmware lower; do
    "$RUSTC" "${sysroot[@]}" --target riscv32imc-unknown-none-elf --edition 2024 \
        --crate-type lib --emit=obj -C opt-level=2 -C target-feature=-c -C panic=abort \
        "$source.rs" -o "$source.o"
done
"$LLD" -m elf32lriscv -T layout.ld --no-relax firmware.o lower.o -o firmware.elf
"$LEAN" Caller.lean | tee kernel.audit
python3 - <<'PY'
from pathlib import Path
import re
goals={"strict_is_not_original", "changed_shift_changes_result", "decode_exact", "execute", "execute_lower", "guarded_index"}
seen=set()
allowed={"propext","Classical.choice","Quot.sound"}
for name, body in re.findall(r"'RattleCaller\.(\w+)' depends on axioms: \[([^\]]*)\]", Path("kernel.audit").read_text()):
    axioms={x.strip() for x in body.split(",") if x.strip()}
    if name in seen or not axioms <= allowed:
        raise ValueError(f"unexpected axiom verdict for {name}: {axioms}")
    seen.add(name)
if seen != goals:
    raise ValueError(f"missing or unexpected kernel verdicts: {seen ^ goals}")
PY
python3 "$here/replay.py" firmware.elf Caller.lean "$QEMU" | tee emulator.log

# Broader actual source slice and authentic upstream shape-fixture inputs.
python3 "$here/shape_extract.py" "$RATTLE_DIR" "$output"
"$RUSTC" "${sysroot[@]}" --target riscv32imc-unknown-none-elf --edition 2024 \
    --crate-type bin -C opt-level=2 -C target-feature=-c -C panic=abort \
    -C linker="$LLD" -C link-arg=-Tlayout.ld -C link-arg=--no-relax -C link-arg=lower.o \
    shape.rs -o shape.elf
python3 "$here/shape_replay.py" shape.elf Caller.lean "$QEMU" | tee shape-emulator.log
python3 -B "$here/verify_edges.py" shape.elf "$LEAN"
bash "$here/matrix.sh"

# Optional independent source kernel replay and checked proof-term composition.
if [[ -n ${ANTT2LEAN_DIR:-} ]]; then
    bridge=$(realpath "$ANTT2LEAN_DIR")
    expected=4e886329bc6fa8b12995ca95701a005fadca3a4c
    [[ $(git -C "$bridge" rev-parse HEAD) == "$expected" ]]
    [[ -z $(git -C "$bridge" status --porcelain) ]]
    PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$bridge" python3 "$here/contract_replay.py" "$output"
fi
