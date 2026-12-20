# Ten filesystem sketches translated from C++

[Results](certificates.json) cover eight development sketches and two previously exposed evaluation sketches, FFat_Test and FFat_time. Both evaluation cases passed the first direct translation attempt. The original .ino files and benchmark split are unchanged.

[prepare.py](prepare.py) verifies the Git blobs and compiles the originals with UBSan against [device.cpp](device.cpp). [lower.py](lower.py) translates preprocessed C++ syntax trees to compatible Rattle. The committed .rt files are generated and checked for drift. The compiler supports these sketches' control flow, helper calls, bounded directory recursion, file operations, time arithmetic and selected device calls. It specializes fixed path operations and configured APIs. It assumes successful path duplication, regular file handles on the data paths, the fixture's calendar and 32-bit volume sizes. Optional second partitions and alternative pin assignments are disabled. The supported bulk transfers use zero-filled blocks. The model checks those bytes during file writes.

## What passed

* Seven fresh-volume boot scenarios exercise mount failure, absent media, failed open, directory and rename failures, partial writes, timer wraparound and successful file operations. Each boot has two polls. Across 210 events the original C++, the extracted Lean command semantics and RV32IM and RV32IMC ports agreed on 67,149 modeled operations. Console text and path values use 32-bit tokens. Device code checks token collisions in the fixture.
* [certify.py](certify.py) verifies each transition using the [complete-table theorem](../finite/Complete.lean), rejecting a changed argument in each sketch. The resulting proof permits any finite sequence of the seven reset traces and the common poll trace. All 128 handler words remain zero. Files, directory entries, time and network state live in the external device. This proof does not quantify over arbitrary disks, mount settings, device errors or hidden C++ state.
* [Ten additional C3 test images](c3/flash.json) run the translated handlers with [ESP-IDF LittleFS](c3/flash.c) on emulated SPI flash. Each starts on an erased partition and runs setup plus two polls. All 18,207 API observations agreed with a separate C++ run on the empty in-memory volume. Five 1 MiB writes and three 1 MiB bulk reads completed. After unmounting and remounting without formatting, paths, file lengths and 32-bit content checksums matched. The checker also verified that the emulated partition changed.

The board adapter uses LittleFS for all ten programs. SPIFFS, FAT and SD-specific behavior is outside the result. Network, capacity, serial output, calendar and timing use deterministic profiles. No removable media or physical flash was tested.

## A failure that the host fixture missed

The initial SDMMC_Test translation omitted three implicit file closes at helper return. The in-memory fixture made writes immediately visible. The flash-backed run instead observed zero bytes available where C++ expected 13, and leaked handles. The frontend now emits operation 948 at the end of the eligible sole-owner scopes. The C++ fixture independently records last-owner destruction. The [negative control](c3/lifetime.json) removes the three closes, boots the altered firmware and reproduces the data mismatch even when close events are excluded from the comparison.

## Rebuild

Use the [image toolchain](../image/README.md#reproduction) and run the following from the repository root.

```sh
bash programs/storage/study.sh
python programs/storage/c3/check.py
diff -u programs/storage/c3/flash.json build/storage/flash.json
diff -u programs/storage/c3/lifetime.json build/storage/lifetime.json
```

The flash experiment uses a private copy of the emulator image. The firmware can format its designated r2rscratch partition. Use disposable images only.
