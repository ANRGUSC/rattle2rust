# Streaming applications

Run `python embedded/apps.py` from the repository root after the setup in [the study](../README.md). This builds five standalone RV32 Linux user-mode executables for each ISA. Each consumes a stream of eight-byte records on standard input, processes them in order starting with state zero, and writes one four-byte next state per record. All fields are unsigned little-endian words. A clean EOF returns status 0, an I/O error returns 1 and an incomplete record returns 2. The driver handles partial reads and writes.

The first word in each record is a register snapshot. The second is the sample. The applications are designed for recorded or simulated data. They do not configure live peripherals.

| Application | Register field | Sample | Output |
|---|---|---|---|
| framer | UART AT command character | Byte in low 8 bits | Bit 31 marks frame end. Bits 30–8 contain saturating length and 7–0 hold XOR. A delimiter starts a new frame on the following event. |
| pulses | RMT RX filter threshold | Pulse width in ticks | High byte counts accepted pulses, low 24 bits accumulate duration, both saturating. The width must strictly exceed the threshold. |
| fader | LEDC duty scale | Brightness target | Current brightness approaches the clipped 10-bit target by at most the programmed step. |
| backlog | TWAI RX message count | Alarm threshold | Low 7 bits give a rounded exponential average with weight 1/4 on new data. Bit 7 signals an alarm until the average falls to half the clipped threshold. |
| watchdog | DMA receive FIFO count | Bit 0 indicates progress | Low 16 bits give saturating stall age. Bits 21–16 give the peak depth. Bit 31 reports eight or more consecutive nonempty ticks without progress. |

For example, once built, send a three-byte frame and a delimiter.

```sh
python -c 'import struct,sys; sys.stdout.buffer.write(b"".join(struct.pack("<II",10,x) for x in b"abc\n"))' | qemu-riscv32 build/embedded/rv32imc/framer/framer.elf | od -An -tx4
```

The last word should be `80000360`. The common assembly loop handles I/O and preserves the state between calls. The decoder and application-specific transition are both translated from Rattle. The runner checks that the linked reader bytes match the standalone proof ledger. Relocation, executable startup and system calls are tested in QEMU and remain outside the standalone proofs.
