# Handling a full transmit FIFO

The integrator writes 160 bytes. A finite queue can fill when the producer
outruns the line. This **separate experimental image** polls for space before
each write. The original integrator and its exact-image certificate stay
unchanged. The certificate does not extend to the new image.

## Reproduce

Use the [same build environment](../../antt-c3-example/README.md#reproduce)
with absolute paths for `RUSTC`, `LLD`, `QEMU` and `LEAN`. From the repository root,
choose an output directory that does not yet exist.

```sh
python3 -B programs/antt-c3-board/paced/check.py ./uart-paced
```

A successful run writes `paced.json`, the generated `LinkedData.lean`,
axiom audits, three ELFs and three emulator UART logs. The checker communicates only with QEMU children
over pipes. No board connection is needed.

## What the probe measures

[UART0 status](https://documentation.espressif.com/esp32-c3_technical_reference_manual_en.pdf)
is at offset `0x1c`. See chapter 26, register 26.19 in manual v1.4. The
count occupies bits 25 through 16. [uart.rs](uart.rs) extracts that unsigned
field, retries when the count is at least 128, and fences the store to
the FIFO. This assumes at least the default 128 bytes of TX storage,
a single producer, ordered MMIO and a count that never understates the
occupancy at the following store.

The checker first rebuilds the pinned original ELF. It reuses the same
kernel object, readings, entry and linker script, replacing only the
transmit routine in a generated copy. It compares both arithmetic leaves
and checks all ten instructions of the linked transmit routine.

| Run | Observation |
| --- | --- |
| Unpaced QEMU | Continue from entry to a breakpoint at the first WFI. Require the exact 160-byte UART stream computed from the original ELF. |
| Saturation | After each status load, overwrite only its destination value with a scripted count and set all unrelated bits. QEMU executes the mask, comparison, branch and store. Test 256 polls, including 96 full readings and 32 drains immediately after sampling. Check the emulator UART at each stop. |
| Negative control | Flip one bit to raise the threshold to 129. Demand that the monitor catch the attempted 129th store into a full queue before executing it. |

The saturation test maintains a host model of the queue. It releases
one byte after every third full reading. The final 160-byte QEMU log
represents accepted bytes. At WFI the model has delivered 32 and still
holds 128. The injected counts deliberately stress the software branch.
They reveal nothing about real device timing.

## Proof boundary

[Backpressure.lean](Backpressure.lean) proves how the RV32 logical shift,
mask and unsigned branch implement the TX count test. A successful poll
permits a single enqueue even if the count has since fallen. For any
finite payload and any sequence of permitted enqueues, stalls and drains,
the concatenation of delivered, queued and pending bytes equals the
original payload, and occupancy stays at most 128.

Each useful transition decreases `queue length + 2 × pending length`
by one. Under the assumption that there is eventually another useful
transition whenever work remains, the entire payload is eventually
delivered in order. A disabled UART, permanently asserted flow control,
another producer or clocks stopping at WFI can violate the assumptions.

[Linked.lean](Linked.lean) fetches little-endian instructions from the
generated loadable segment. It checks 17 AUIPC/JALR caller pairs and the
ten 32-bit instructions of the transmit routine. For any such call with
`n` full readings followed by space, `Paced.transmit` proves that execution
returns to the instruction after the pair in exactly `12 + 4n` instructions.
It consumes those readings, writes the argument to UART0 once and preserves
all registers apart from the link register and three temporaries.
`Paced.refines` connects that result to the queue invariant for a byte
argument and a final count that still bounds occupancy at the store.

The ELF extractor supplies the segment and call-site list. The instruction
model assumes stable code, ordered I/O and uninterrupted execution. It
treats fences as preserving this order. The proof starts at individual
calls. The formatting logic between calls, complete startup-to-WFI proof
for this variant and physical wire capture remain open.
