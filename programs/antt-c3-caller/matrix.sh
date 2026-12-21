# Keep the bounded differential experiment separate from the exact-byte ELF.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir matrix
cp generated.rs shape.rs lower.o layout.ld "$here/matrix.rs" matrix/
cd matrix
sysroot=()
if [[ -n ${RUST_SYSROOT:-} ]]; then sysroot=(--sysroot "$RUST_SYSROOT"); fi
for name in original broken-chain; do
    if [[ $name == broken-chain ]]; then
        python3 - <<'PY'
from pathlib import Path
file = Path("generated.rs")
source = file.read_text()
start = source.index("fn find_from(")
end = source.index("fn first_valid(", start)
if source[start:end].count("link = entry.next;") != 1:
    raise ValueError("expected exactly one lookup chain traversal")
file.write_text(source[:start] + source[start:end].replace("link = entry.next;", "link = 0;") + source[end:])
PY
    fi
    "$RUSTC" "${sysroot[@]}" --target riscv32imc-unknown-none-elf --edition 2024 \
        --crate-type bin --cfg matrix -C opt-level=2 -C target-feature=-c -C panic=abort \
        -C linker="$LLD" -C link-arg=-Tlayout.ld -C link-arg=--no-relax -C link-arg=lower.o \
        shape.rs -o "$name.elf"
done
python3 "$here/matrix_replay.py" "$QEMU" original.elf broken-chain.elf
