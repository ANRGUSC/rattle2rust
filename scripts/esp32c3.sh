#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
dir=build/c3
mkdir -p "$dir"
cat examples/{bounded,max,mac}.rt > "$dir/kernels.rt"
./rattle2rust build "$dir/kernels.rt" --target rv32imc --out "$dir"
cp "$dir/rv32imc.o" esp32c3/main/kernels.o
if [[ ${1:-} == --qemu ]]; then
  tool="${CLANG:-clang-19}"
  for source in esp32c3/main/checks.c esp32c3/smoke.S; do
    "$tool" --target=riscv32-unknown-elf -march=rv32imc -mabi=ilp32 -Os -ffreestanding -c "$source" -o "$dir/$(basename "$source").o"
  done
  host=$(rustc -vV | awk '/^host:/ {print $2}')
  linker="$(rustc --print sysroot)/lib/rustlib/$host/bin/rust-lld"
  "$linker" -flavor gnu -m elf32lriscv --no-relax -Ttext 0x42010000 -e _start \
    "$dir/smoke.S.o" "$dir/checks.c.o" esp32c3/main/kernels.o -o "$dir/smoke.elf"
  qemu-riscv32 "$dir/smoke.elf"
  echo 'C calling Rust on RV32IMC passed all four checks'
fi
