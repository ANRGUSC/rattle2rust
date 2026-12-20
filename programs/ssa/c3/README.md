# ESP32-C3 paired RAM trials

This kit compares the original C++ application logic and the typed Rattle translation for the same frozen sketch. Each pair uses the same device model, input profile and addresses. Only the serial console uses the board hardware. Wi-Fi, Bluetooth, sensors, storage, timers and other SDK services remain simulated. The tests do not join real networks.

The ports directory contains the actual generated .rt text, indexed from 001 to 100. The manifest links each port to the exact upstream sketch and records both file identities.

The 800 images cover 100 sketches, four profiles and two implementations. Index 9 is the original empty template. Each image is a small ESP32-C3 ROM image for **volatile RAM loading**. Do not install it as an application partition or bootloader. A successful result measures agreement with the recorded observation. A UART log alone cannot establish where it was produced.

## Check the kit locally

Use Python 3.11 or newer in this directory. Verification requires only the standard library and leaves serial ports untouched.

```sh
python trial.py verify
```

The verifier checks the expected image hashes, C3 chip fields, RAM addresses, entry point, sketch and profile tags, and code isolation for all pairs. These checks assume a trusted copy of the manifest. The original sketch code region in every translated image contains zeros.

If the kit includes the optional emulation captures, the next command checks the two recorded observations in each trial against the expected digest. It is also useful for checking a directory of local serial trials.

```sh
python trial.py replay captures
```

## Run one pair on a board

Use a dedicated ESP32-C3 development board with a USB-to-UART bridge connected to UART0 and automatic download/reset control. Close serial monitors. Disconnect actuators and stop other work on the board. The command resets the chip twice, so volatile state is lost. It uses the ROM's RAM loader and issues no flash or eFuse programming commands. The normal firmware can start again on reset. This path has been tested against the emulated C3 ROM. A physical board run remains outstanding.

```sh
python -m pip install esptool==4.9.0
python trial.py ram --case 8 --profile 0 --port /dev/ttyUSB0 --out first-trial
```

Replace the port with the board's actual UART port, such as COM5 on Windows. Use a new output directory. Index 8 exercises ESP-NOW priority calculation with a simulated MAC address. Its responsive run should report 31 calls. The initial trial takes two uploads. To exercise the whole ready profile on the dedicated board, use the following command for 200 uploads.

```sh
python trial.py ram --all --profile 0 --port /dev/ttyUSB0 --out ready-trials
```

| Profile | Virtual service behavior |
|---|---|
| 0 | Responsive services |
| 1 | Selected readiness checks remain false |
| 2 | HTTP failure and a longer clock synchronization delay |
| 3 | Delayed readiness and HTTP 404 |

The runner records the two serial captures, firmware and trace digests, chip description, profile, baud rate and start time in a separate directory per pair. It verifies the console output against the manifest and compares both transcripts. It stops on an error and keeps captured bytes for diagnosis. Preserve these files along with the board model, USB adapter, reset conditions and test operator's notes. A prefix at index 73 in profile 1 is expected because the Bluetooth sketch retries forever when the service stays offline. The logger stops at 2,048 calls.

## Reproduce with the emulator

On Linux with Espressif QEMU 9.0.0 (esp_develop_9.0.0_20240606) on PATH and esptool 4.9.0 installed, the following command creates a private virtual serial port for each ROM boot. No board is accessed. The emulator runner retries a failed initial connection up to eleven times and records each failure in the .sync files. Transfer and comparison failures are fatal.

```sh
python emulate.py . virtual-trials --cases 8 9 73 --profile 1
```

Remove the cases option to run all 100 pairs. Set --jobs 1 to serialize these emulated trials.

## Provenance

The input revision is espressif/arduino-esp32 ac961f671abd5ae1da0a15fd4bee71ed807c2cf3. The image builder and custody checks are in ANRGUSC/rattle2rust under programs/ssa. For the original Arduino source see [the pinned release](https://github.com/espressif/arduino-esp32/tree/ac961f671abd5ae1da0a15fd4bee71ed807c2cf3). Keep this research kit private. Third-party notices and licenses in the upstream distribution continue to apply.
