#!/usr/bin/env bash
set -euo pipefail
p=riscv32-esp-elf
id="$IDF_LIBS/esp32c3"
here=$(cd "$(dirname "$0")" && pwd)
# Identify the test data and both components of the test runner.
runner=main.c
if [[ "${1:-}" == "live" ]]; then runner=live.c; fi
cat bank.bin bank.rs "$here/$runner" | sha256sum | cut -d' ' -f1 >build.id
"$p-gcc" "-DR2R_ID=\"$(cat build.id)\"" @"$id/flags/c_flags" @"$id/flags/defines" -iprefix "$id/include/" @"$id/flags/includes" -I"$id/dio_qspi/include" -Os -g0 -c "$here/$runner" -o main.o
# Standalone IDF app_main, no Arduino setup/loop or wrapped loggers.
sed -E 's/-u _Z(5setup|4loop)v//g; s/-Wl,--wrap=[^ ]+//g' "$id/flags/ld_flags" > flags
"$p-g++" -L"$id/lib" -L"$id/ld" -L"$id/dio_qspi" @flags @"$id/flags/ld_scripts" -Wl,-Map=board.map -Wl,--start-group main.o libbank.a @"$id/flags/ld_libs" -Wl,--end-group -o board.elf
"$p-size" board.elf
