# From the linked sample buffer to UART

Run [check.py](check.py) as described in the [example guide](README.md). The loop audit writes `loop.json` and individual Lean logs in its fresh build directory. To repeat that stage on the same fresh artifacts, use `python3 -B programs/antt-c3-example/check_loop.py /path/to/output` with the same Lean toolchain. The replay reuses the preceding checked source, parser and machine modules.

## Two independent placements

The [original linker script](../antt-c3-caller/layout.ld) and the [second script](relocated.ld) use identical Rust, reading data and kernel object bytes. The second changes the entry call, swaps the order of the two arithmetic functions and moves the buffer, changing both PC-relative calls and the absolute address loaded during setup.

| Location | Original | Relocated |
| --- | --- | --- |
| ELF entry | `0x40380000` | `0x40382000` |
| `firmware_main` | `0x40380012` | `0x40382040` |
| `r2r_weighted` | `0x4038017c` | `0x40382200` |
| `r2r_advance` | `0x40380178` | `0x40382280` |
| Sample buffer | `0x40380184` | `0x40382400` |
| First WFI | `0x40380172` | `0x403821a0` |

[image_layout.py](image_layout.py) reads the entry and symbols from a single identity-mapped, executable ELF load segment and locates the unique aligned sample buffer. The loader supplies the bytes and addresses as data. The same Lean proof files are checked twice. [Loaded.lean](Loaded.lean) checks alignment, ordering, disjointness, bounds and the actual byte slices for entry, main, both leaves and all 36 little-endian words. The instruction proofs check the computed targets and buffer pointer against those addresses. The `certified_boot` theorem starts with the segment check in `runLoaded`. The `reject_mutant` theorem checks the single changed byte in the second ELF at each placement and rejects that segment with the original certificate.

The checker exchanges the two firmware ELFs while retaining the original emulator evidence and requires rejection in both directions. It repeats the test after updating just the file digest. The recorded loaded regions must still reject the swap. See `swapped_elf_rejected` and `swapped_regions_rejected` in `loop.json`.

These proofs cover two concrete links. They require the specified instruction shape and lengths, code before data, positive 12-bit call displacements with zero AUIPC upper immediate, and a nonnegative low 12-bit buffer displacement. The checker reuses the source and leaf proofs after comparing the two parsed expressions and executable leaf bytes. `report.json` and `loop.json` retain the original fields and nest the second result at `firmware.relocated` and `relocated` respectively. The generated sources, audits, ELF images and traces for the second link are in `relocated/`.

## Two scopes of execution

* **Arbitrary input at the loop head.** [Loop.lean](Loop.lean) proves the compiled loop implements the stream function for every nonempty list laid out in stable word memory, any initial total and arbitrary remaining registers satisfying the UART constants. The cursor points at the ticks field and reads the preceding two words as the left and right values. The end pointer must first match after the last 12-byte stride. The proof models 32-bit addresses. A zero-length buffer is outside the compiled do-while loop's domain.
* **The linked input.** [Linked.lean](Linked.lean) checks the twelve triples in the ELF load segment against the intended readings. Initialization sets the starting total to 4,294,967,290. The theorem proves the final total 6,141,934 and all 156 ordered UART stores for the twelve `SUM` lines. The Lean output calculation is compared to the totals recorded by the independent emulator run. The ABI-level theorem separately covers arbitrary finite lists, including an empty one.

## Code covered by the loop theorem

The 300 bytes at offsets `0x1a` up to but excluding `0x146` in `firmware_main` comprise initialization after stack saves, the loop and all hexadecimal output branches. The 12 bytes in the two leaf symbols are additional.

| Code | Method |
|---|---|
| Register and buffer setup, sample loads, calls, loop branch | [LoopCore.lean](LoopCore.lean) decodes the linked instructions. Both JALR targets and both leaf return addresses determine the next PC. |
| Two arithmetic operations | [Machine.lean](Machine.lean) executes the complete linked leaf symbols. [Stream.lean](Stream.lean) connects their results to the parsed Rattle expressions and translated arithmetic laws. |
| UART formatting and pointer advance | [UART.lean](UART.lean) re-encodes straight-line operations and structured branch sequences against the linked bytes. Its semantics covers each chosen arm, including the backwards jump to the final digit store. |
| Loop and output | Induction over readings proves exact modular accumulation, output and exit. The checker also inspects the elaborated proof dependencies. |

The model assumes successful little-endian word reads, a stable sample buffer, fixed code, no interrupts and memory-mapped output that records writes without modifying the input. It proves ordered writes to `0x60000000`. Electrical delivery, UART timing and any real sensor remain external. The Python ELF reader, mapping to Lean inputs, instruction semantics and structured branch interpretation are trusted. The new Lean proofs permit only `propext`, `Classical.choice` and `Quot.sound`.

## Entry through the first wait instruction

[Boot.lean](Boot.lean) extends the loop result to the ELF entry. It matches the linked entry sequence, compressed frame setup, each stack spill and final UART instructions against straight-line instruction templates. The 12 stack writes to `0x3fcbffd0` through `0x3fcbfffc` explicitly update the memory model. Lean checks the sample layout again in that updated memory. The four final writes spell `END` and a newline, bringing the total to 160 UART stores. The final accumulator value is the result at loop exit, before the trailer reuses registers.

The certificate covers 12 entry bytes, 356 bytes of `firmware_main` including the first reached WFI at offset `0x160`, and 12 leaf bytes. These 380 bytes include alternative branch arms. The checked image is already loaded at its linked addresses. Executing a boot ROM, delivering interrupts, waking from WFI and resuming an inactive return path are outside this statement. The stack must be writable and all mapped accesses must succeed. Entry and trailer templates, like the structured UART model, are part of the trusted instruction interpretation.
