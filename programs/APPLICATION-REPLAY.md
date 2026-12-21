# Rechecking the private application evidence

The two archives hold generated evidence. Use the matching repository
checkout for the verifier and Lean sources. On Linux x86-64, install the
repository's Python dependencies, GNU binutils and Lean 4.37.1. Set
`LEAN` to the absolute Lean executable if it is not on PATH. Both commands
write their reports as JSON on standard output, use temporary directories
and fail on a different archive digest. Neither executes an archived ELF.

```sh
python3 -B programs/antt-sensor/archive.py --json /path/to/C3-Verification-Evidence.zip
python3 -B programs/replay_evidence.py /path/to/Zlib-Bluetooth-Evidence.zip
```

Compare the results with the [sensor report](antt-sensor/observed/replay.json)
and [application report](application-replay.json). The archives need no network
access after tool installation. To rerun the producers, use the full build
instructions for each experiment.

| Experiment | What the replay establishes | Remaining assumptions |
| --- | --- | --- |
| [Sensor](antt-sensor/README.md) | Two ELF layouts, four instruction traces, seven rejected changes, both Lean proofs | Rattle proof file identity, printed obligation importer, valid memory and MMIO model |
| [Bluetooth](ssa/README.md) | RV32IM native and isolated code bytes match the pinned pair. Two arbitrary waits permit joint return or continued polling. | Concrete native evaluation, abstract device replies, post-constructor state |
| [Zlib producer](antt-zlib/README.md) | Original whole-program verdict identity, checked MIR digest, 74 AnTT objects and reported zero status in seven samples | Compiler verdict and exported evidence, without an independent AnTT kernel replay |
| [Zlib on C3](antt-zlib/rv32/README.md) | Regenerate the failure theorem from the ELF and QEMU log. Check 321 transitions and four altered cases in Lean. | Recorded marker registers, cursor 11, successful UART stores and interrupt-free execution up to WFI |

The [upstream Zlib build](https://github.com/ANRGUSC/rattle2rust/actions/runs/50841568055)
supplied the original verdict. Only the `round_trip` application and `zip`
library source files occur in both exported source ledgers. Their digests
match. This leaves a full translation proof for the other codec components
open. A resource abort is permitted under the upstream guarantee.

The [Bluetooth build](https://github.com/ANRGUSC/rattle2rust/actions/runs/50846338952)
reproduced all four profiles on both targets. The recorder still stops after
2,048 requests in one profile. The separate RV32IM proof addresses retry
counts beyond that limit. It leaves general concurrency and chip behavior
outside the theorem. The [firmware proof run](https://github.com/ANRGUSC/rattle2rust/actions/runs/50848449941)
also rebuilt the sensor from pinned inputs. None of these runs is a board measurement.
