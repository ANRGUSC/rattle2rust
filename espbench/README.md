# ESP32 programs

Frozen before porting. The units are 100 Arduino ESP32 example sketches from [Espressif 3.2.1](https://github.com/espressif/arduino-esp32/tree/ac961f671abd5ae1da0a15fd4bee71ed807c2cf3/libraries). The enclosing example directory at the pinned revision supplies any supporting files. The selector uses tree metadata and favors small sketches after explicit family and path exclusions. It samples one repository and makes no claim that every example runs on every ESP32 chip.

Run `python espbench/freeze.py | diff - espbench/programs.json` to regenerate. A seeded subset search places whole library or peripheral families in the 20-program test set. The remaining 80 programs form the development set. Different families can still use the same underlying SDK. Keep failures in the denominator.

Use only development sources for implementation and tuning. Lock the translator, runtime, porting protocol and tests before opening the other 20 sources. Evaluate those once without shared changes. Track syntax, translation, complete program behavior under an explicit hardware model and hardware runs separately. A port of just one operation earns no full-program credit.
