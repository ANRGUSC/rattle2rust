#!/usr/bin/env bash
set -euo pipefail
p=riscv32-esp-elf
id="$IDF_LIBS/esp32c3"
here=$(cd "$(dirname "$0")" && pwd)
"$p-g++" "-DR2R_ID=\"$(cat build.id)\"" @"$id/flags/cpp_flags" @"$id/flags/defines" -iprefix "$id/include/" @"$id/flags/includes" -I"$id/dio_qspi/include" -I. -Os -g0 -c "$here/tasks.cpp" -o main.o
sed -E 's/-u _Z(5setup|4loop)v//g; s/-Wl,--wrap=[^ ]+//g' "$id/flags/ld_flags" > flags
"$p-g++" -L"$id/lib" -L"$id/ld" -L"$id/dio_qspi" @flags @"$id/flags/ld_scripts" -Wl,-Map=board.map -Wl,--start-group main.o libprogram_rv32imc.a @"$id/flags/ld_libs" -Wl,--end-group -o board.elf
bash "$here/../image/board/flash.sh"
