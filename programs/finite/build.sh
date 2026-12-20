#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$1"
rustc +1.90.0 --edition 2021 --target riscv32im-unknown-none-elf -Copt-level=3 -Clto=fat -Coverflow-checks=yes -Cpanic=abort --crate-type staticlib "$src/wrapper.rs" --extern program=libprogram_rv32im.rlib -o libport.a
riscv32-esp-elf-g++ -march=rv32im -mabi=ilp32 -mno-relax -std=c++17 -O3 -ffunction-sections -fdata-sections -fno-exceptions -fno-rtti -fno-jump-tables -nostdlib -nostdinc -I . -DTOUCH="$2" "$src/${3:-abi.cpp}" "$src/abi.S" libport.a -Wl,--no-relax,--gc-sections,-u,translated,-u,_Z4loopv,-e,_Z5setupv,-Ttext=0x10000,-Tdata=0x20000 "${@:4}" -o pair.elf
