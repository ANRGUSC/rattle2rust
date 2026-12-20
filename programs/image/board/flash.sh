#!/usr/bin/env bash
# Generate a local emulator image only. No serial writes.
set -euo pipefail
tool=(python -m esptool --chip esp32c3)
flags=(--flash_mode dio --flash_freq 40m --flash_size 4MB)
"${tool[@]}" elf2image "${flags[@]}" -o boot.bin "$IDF_LIBS/esp32c3/bin/bootloader_dio_40m.elf"
"${tool[@]}" elf2image "${flags[@]}" --elf-sha256-offset 0xb0 -o app.bin board.elf
cat >parts.csv <<PART
nvs,data,nvs,0x9000,0x6000
phy_init,data,phy,0xf000,0x1000
factory,app,factory,0x10000,0x3e0000
coredump,data,coredump,0x3f0000,0x10000
PART
python "$ARDUINO_CORE/tools/gen_esp32part.py" -q parts.csv parts.bin
"${tool[@]}" merge_bin -o flash.bin --fill-flash-size 4MB 0x0 boot.bin 0x8000 parts.bin 0x10000 app.bin
