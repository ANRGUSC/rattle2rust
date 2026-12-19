# ESP32-C3 caller example

From the repository root run `scripts/esp32c3.sh --qemu`. This generates a no_std RV32IMC object for three kernels and compiles the same ILP32 C caller used by the board project. A small Linux user-mode entry point runs four checks under qemu-riscv32. Exit codes 1 through 4 identify the failing call. Omit `--qemu` if only generating the object.

To try the board project from an ESP-IDF environment, generate the object first, then run the following.

```sh
cd esp32c3
idf.py set-target esp32c3
idf.py build
```

The C caller has been exercised under QEMU user mode. No ESP-IDF toolchain or physical board was available to test the CMake project, flashing, boot, serial output or peripherals. The certificates for individual leaf binaries do not apply automatically to the relocated firmware. Extract and verify the final linked image separately before making any firmware-level claim. Keep the caller inside each input domain, in particular x < 4096 for increase.
