# From the linked sample buffer to UART

Run [check.py](check.py) as described in the [example guide](README.md). The loop audit writes `loop.json` and individual Lean logs in its fresh build directory. To repeat that stage on the same fresh artifacts, use `python3 -B programs/antt-c3-example/check_loop.py /path/to/output` with the same Lean toolchain. The replay reuses the preceding checked source, parser and machine modules.

## Two scopes of execution

* **Arbitrary input at the loop head.** [Loop.lean](Loop.lean) proves the compiled loop implements the stream function for every nonempty list laid out in stable word memory, any initial total and arbitrary remaining registers satisfying the UART constants. The cursor points at the ticks field and reads the preceding two words as the left and right values. The end pointer must first match after the last 12-byte stride. The proof models 32-bit addresses. A zero-length buffer is outside the compiled do-while loop's domain.
* **The linked input.** [Linked.lean](Linked.lean) checks the twelve triples in the ELF load segment against the intended readings. Initialization sets the starting total to 4,294,967,290. The theorem proves the final total 6,141,934 and all 156 ordered UART stores for the twelve `SUM` lines. The Lean output calculation is compared to the totals recorded by the independent emulator run. The ABI-level theorem separately covers arbitrary finite lists, including an empty one.

## Code covered by the loop theorem

The 300 bytes from `0x4038002c` up to `0x40380158` comprise initialization after stack saves, the loop and all hexadecimal output branches. The 12 bytes in the two leaf symbols are additional.

| Code | Method |
|---|---|
| Register and buffer setup, sample loads, calls, loop branch | [LoopCore.lean](LoopCore.lean) decodes the linked instructions. Both JALR targets and both leaf return addresses determine the next PC. |
| Two arithmetic operations | [Machine.lean](Machine.lean) executes the complete linked leaf symbols. [Stream.lean](Stream.lean) connects their results to the parsed Rattle expressions and translated arithmetic laws. |
| UART formatting and pointer advance | [UART.lean](UART.lean) re-encodes straight-line operations and structured branch sequences against the linked bytes. Its semantics covers each chosen arm, including the backwards jump to the final digit store. |
| Loop and output | Induction over readings proves exact modular accumulation, output and exit. The checker also inspects the elaborated proof dependencies. |

The model assumes successful little-endian word reads, a stable sample buffer, fixed code, no interrupts and memory-mapped output that records writes without modifying the input. It proves ordered writes to `0x60000000`. Electrical delivery, UART timing and any real sensor remain external. The Python ELF reader, mapping to Lean inputs, instruction semantics and structured branch interpretation are trusted. The new Lean proofs permit only `propext`, `Classical.choice` and `Quot.sound`.

## Entry through the first wait instruction

[Boot.lean](Boot.lean) extends the loop result to the ELF entry. It matches the linked entry sequence, compressed frame setup, each stack spill and final UART instructions against straight-line instruction templates. The 12 stack writes to `0x3fcbffd0` through `0x3fcbfffc` explicitly update the memory model. Lean checks the sample layout again in that updated memory. The four final writes spell `END` and a newline, bringing the total to 160 UART stores. The final accumulator value is the result at loop exit, before the trailer reuses registers.

The certificate covers 12 entry bytes, 356 bytes of `firmware_main` including the first reached WFI at `0x40380172`, and 12 leaf bytes. These 380 bytes include alternative branch arms. The checked image is already loaded at its linked addresses. Executing a boot ROM, delivering interrupts, waking from WFI and resuming an inactive return path are outside this statement. The stack must be writable and all mapped accesses must succeed. Entry and trailer templates, like the structured UART model, are part of the trusted instruction interpretation.
