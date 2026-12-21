# A bounded RV32 replay of the original lean-zip application

The upstream Rattle verdict targets x86-64 Linux. This experiment takes the executable source of the same lean-zip variant to RV32IMC through a separate Rust projection. It runs the original `round_trip` and `comes_back` bodies, the compression search and block writers, the inflate decoder, and the portable Adler-32 implementation. The command-line entry point becomes a deterministic test loop. No host codec runs on the target.

| Observed machine | Arena | Successful round trips | Outcome |
| --- | ---: | ---: | --- |
| [QEMU virt](observed/virt.json) | 8 MiB | 55 | All levels 0 through 10 on five binary inputs |
| [QEMU esp32c3](observed/esp32c3.json) | 80 KiB | 4 | Level 0 succeeded on the four short inputs. Level 1 exhausted the arena on empty input. |

The inputs have lengths 0, 1, 5, 256 and 32,768. They cover embedded NULs, every byte value and repetitions of a 256-byte sequence. The last input runs only on virt. For each successful round trip, a separate call to the same compressor emits the full stream. Python zlib decodes it independently. On virt, the length-prefixed stream digests across all eleven levels must match [the original x86-64 Rattle binary filters](../interop-linux-x86_64.json) for every input. The largest observed virt round-trip bump was 3,192,352 bytes. This allocator retains dropped blocks until reset, so that count is specific to this test.

## Reproduce

Run from the Rattle2Rust repository root with Python 3.11+, Rust 1.97.0, the `riscv32imc-unknown-none-elf` target, `ld.lld`, GNU `readelf`, Lean and Espressif QEMU 9.0.0 (`esp_develop_9.0.0_20240606`). Set `RATTLE_DIR` to the root of anthropics/rattle at `3237c1496bb7566637d2bacf51c67d8c984d4e56`. The script honors `QEMU`, `RUSTC`, `LLD` and optional `RUST_SYSROOT`.

```sh
set -eu
d=programs/antt-zlib/rv32
out=$(mktemp -d)
python3 -B "$d/test_rv32.py"
lean "$d/Capacity.lean"
python3 -B "$d/run.py" "$RATTLE_DIR/rattle" "$out/virt"
python3 -B "$d/run.py" "$RATTLE_DIR/rattle" "$out/esp32c3" --c3
```

Each run leaves the 35-file source ledger, projected Rust, linker script, ELF, raw UART and a JSON receipt. The C3 run also leaves the filtered QEMU register trace. Successful checks write `result.json` last. The runner terminates QEMU after reading the final marker. The emulator's resulting termination diagnostic is expected.

## What runs and what is assumed

[lower.py](lower.py) pins the input ledger and the projected Rust hash. It joins eleven crates as Rust modules, drops proof-only declarations, clauses and the optional x86 assembly, and retains the Adler source fallback. [compat.rs](compat.rs) implements the slice helper and lane operations with scalar Rust. The projection uses Rust core and alloc, initializes integer vectors with zeros, and enables overflow checks. It is specific to the pinned inputs. The source transformation and Rust compilation have no equivalence proof.

[firmware.rs](firmware.rs) assumes one hart, disabled interrupts and a four-byte-aligned bump arena. The C3 experiment reserves 80 KiB at `0x3fc98000`, keeps at least 64 KiB for the stack beneath `0x3fcc0000`, and bounds code at `0x40380000` to 96 KiB. This is a chosen memory budget. It does not measure the RAM available on a physical board. The allocator resets after each complete call when no allocated references remain.

The [level-one search](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/third_party/lean-zip/lean_matches/src/greedy.rt#L25-L29) allocates `vec![0; SLOTS]` before examining whether the input has any triples. The [heads table](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/third_party/lean-zip/lean_matches/src/chains.rt#L12-L38) contains 65,536 u32 values. For empty input, `compress_bound(0)` requests 11 bytes first. The next allocation starts at byte 12 after alignment. The table requires 262,144 more bytes.

The [C3 UART](observed/uart.txt) and [register trace](observed/registers.txt) are checked separately. A return-only marker immediately before the original allocation receives 65,536 and 4. QEMU then reaches the allocator's failure entry with the aligned start, request size and capacity in a0 through a2, followed by the linked WFI address. The checker resolves those addresses from the ELF and checks the WFI encoding. These are three pre-states, not a full instruction trace.

[Capacity.lean](Capacity.lean) proves rejection for any arena smaller than the table and the exact 262,156-byte threshold for this allocation at cursor 11. The theorem is about the modeled allocator. The relationship between the model and the linked run is tested. A proof of that relationship, a full Rattle-to-RV32 refinement theorem and physical hardware measurements remain open.
