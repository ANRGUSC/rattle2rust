#!/usr/bin/env bash
set -euo pipefail
p=riscv32-esp-elf
id="$IDF_LIBS/esp32c3"
here=$(cd "$(dirname "$0")" && pwd)
"$p-gcc" "-DR2R_ID=\"$(cat build.id)\"" @"$id/flags/c_flags" @"$id/flags/defines" -iprefix "$id/include/" @"$id/flags/includes" -I"$id/dio_qspi/include" -I. -Os -g0 -c "$here/flash.c" -o main.o
sed -E 's/-u _Z(5setup|4loop)v//g; s/-Wl,--wrap=[^ ]+//g' "$id/flags/ld_flags" > flags
"$p-g++" -L"$id/lib" -L"$id/ld" -L"$id/dio_qspi" @flags @"$id/flags/ld_scripts" -Wl,-Map=board.map -Wl,--start-group main.o libprogram_rv32imc.a @"$id/flags/ld_libs" -Wl,--end-group -o board.elf
tool=(python -m esptool --chip esp32c3)
flags=(--flash_mode dio --flash_freq 40m --flash_size 4MB)
"${tool[@]}" elf2image "${flags[@]}" -o boot.bin "$id/bin/bootloader_dio_40m.elf"
"${tool[@]}" elf2image "${flags[@]}" --elf-sha256-offset 0xb0 -o app.bin board.elf
cat >parts.csv <<PART
nvs,data,nvs,0x9000,0x6000
phy_init,data,phy,0xf000,0x1000
factory,app,factory,0x10000,0x170000
r2rscratch,data,0x83,0x180000,0x270000
coredump,data,coredump,0x3f0000,0x10000
PART
python "$ARDUINO_CORE/tools/gen_esp32part.py" -q parts.csv parts.bin
"${tool[@]}" merge_bin -o flash.bin --fill-flash-size 4MB 0x0 boot.bin 0x8000 parts.bin 0x10000 app.bin
