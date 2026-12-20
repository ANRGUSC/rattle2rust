# Checking ESP32-C3 serial captures

[capture.py](capture.py) checks raw serial logs against the published results for 100 [individual translations](../aot/), ten [storage programs](../storage/) and one [FreeRTOS experiment](../rtos/). The last eleven repeat benchmark indices with different device bindings. There are still 100 programs.

Capture one complete boot from the ESP-ROM line through the newline ending APP done. Use the matching build, service profile and initial storage contents. Preserve the original bytes. Example commands from the repository root follow.

```sh
python programs/board/capture.py aot 1 build/aot/001/uart.log
python programs/board/capture.py storage 57 build/storage/SDMMC_Test/c3/uart.log
python programs/board/capture.py queue 23 build/rtos/uart.log
python programs/board/capture.py replay
```

A dash in place of a log reads standard input. Replay requires the local emulator builds. It checks all 111 transcripts and rejects 444 altered copies covering truncation, repeated startup, wrong identity and changed payloads. The queue checker also reconstructs every message. It requires the recorded scheduling counters, so an alternative schedule can fail this strict comparison.

The tool only reads logs. A matching digest establishes agreement with the expected observation. It cannot establish origin. For a physical run retain independently collected board model and revision, firmware digest, flash layout, initial partition state, serial settings, power/reset sequence, raw capture and any peripheral measurements. The storage suite formats a dedicated scratch partition. Only use a disposable target prepared for the test layout. No physical results have been recorded.
