# C firmware interface

The program backend can export a static library with the two functions in [rattle.h](rattle.h). Call `r2r_event` with a zero-initialized, aligned 128-word state array and dispatch events serially. The program calls the synchronous `r2r_device` provided by the board. The caller owns the array and must prevent concurrent access and reentry, including from interrupts. The library calls the platform's abort routine on panic.

```sh
./rattle2rust program espbench/ports/AnalogRead.rt --target rv32imc --out build/adc --c-abi
bash espbench/board/test.sh
```

Link exactly one library. The example [board.ino](board.ino) provides the Arduino calls used by AnalogRead, WireScan and StartCounter. Add the generated archive to your board linker inputs, after the sketch object. For a different program, supply the corresponding device operations. AnalogRead samples GPIO 2. WireScan uses the board's default I²C pins. StartCounter writes preferences and restarts the board every ten seconds. The SPI example in the benchmark assumes two buses, which are not available on every target.

The test script links each of these three programs with a freestanding C device simulator and checks the resulting executable in qemu-riscv32 on both architectures. This checks the C ABI and selected outputs. The Arduino adapter has not been built with the vendor toolchain or run on hardware.
