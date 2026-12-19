#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
host=$(rustc -vV | awk '/^host:/ {print $2}')
linker="$(rustc --print sysroot)/lib/rustlib/$host/bin/rust-lld"
for arch in rv32im rv32imc; do
 for name in AnalogRead WireScan StartCounter; do
    dir="build/board/$name"
    n=0
    case "$name" in
      AnalogRead) count=7;;
      WireScan) count=257; n=126;;
      StartCounter) count=10;;
    esac
    ./rattle2rust program "espbench/ports/$name.rt" --target "$arch" --out "$dir" --c-abi
    for src in espbench/board/test.c esp32c3/smoke.S; do
        clang-19 --target=riscv32-unknown-elf -march="$arch" -mabi=ilp32 -Os -ffreestanding -DEXPECTED=$count -DADDRESSES=$n -c "$src" -o "$dir/$(basename "$src").o"
    done
    "$linker" -flavor gnu -m elf32lriscv --gc-sections --no-relax -Ttext 0x42010000 -e _start "$dir/smoke.S.o" "$dir/test.c.o" "$dir/libprogram_$arch.a" -o "$dir/$arch.elf"
    qemu-riscv32 "$dir/$arch.elf"
    echo "$arch $name passed"
 done
done
