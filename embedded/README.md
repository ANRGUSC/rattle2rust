# ESP32-C3 field readers

The frozen cohort comes from [esp32c3 0.28.0](https://static.crates.io/crates/esp32c3/esp32c3-0.28.0.crate). The selector reads documented inclusive bit ranges on zero-argument register reader methods, sorts by path and name, takes turns across 18 peripheral groups and skips layouts already seen. It imports no compiler code. We fixed the peripheral list ourselves. The upstream PAC authors supplied the layouts independently of Rattle2Rust. This is a task-specific sample, not a blind sample of general embedded programs.

Each Rattle port takes a snapshot word and returns a zero-extended field. Port generation replaces the Rust receiver, wrapper types and casts with scalar inputs and output. It does not compile the original Rust crate or access hardware. The mathematical postcondition uses division and remainder. The body uses shifts and bitwise masks. The 100 different layouts share one algorithm. Correctness assumes the documented layout itself is correct.

From the repository root after setup with Rattle and activating the virtual environment, run

```sh
python embedded/select_fields.py /path/to/esp32c3-0.28.0.crate | diff - embedded/fields.tsv
python embedded/fields.py
python embedded/execute.py
python embedded/headers.py
```

The archive is needed only to reproduce selection. The pinned Rattle grammar checks batches of ten. The isolated header host runs both AnTT kernels, then changes the first modulus as a negative control. The execution ledger records the exact text bytes and ELF digests. The two emulators each run the same 128 vectors per image, including each one-hot input, field boundaries and seeded random words.

## Machine proofs

Run `python embedded/allproofs.py` after building the fields. Then run `python embedded/archive.py` to bind the proofs to the emulator ledger and create `build/embedded/certificates.zip`. The tracked archive includes the 200 ELFs, ten Lean modules with their dependency audits, the source of the Rattle header proofs, the raw header table and compact AnTT audit. Each Lean module can also be rechecked directly with `lake env lean -M1600 -j2 /absolute/path/to/module.lean` from the prepared RV2Lean checkout.

All 200 proofs establish a normal return, the modeled frame, equality with the source expression, the exact mathematical field value, its range and satisfaction of the shared contract for all input words. There is no input restriction beyond the word type. The two-shift optimization originally exhausted the Lean kernel memory budget on large constants. Field.lean proves the sequence parametrically and instantiates it against the byte-specific validation theorem for each image. All checks use the trust assumptions in the [contract study](../docs/Rattle2Rust-Contracts.md), including the isolated-header host, the external pairing of formulas, and the return convention. The generated sources do not establish correspondence with an upstream Rust implementation or a peripheral. The execution of a full linked application is a separate experiment.

## Independent reader comparison

Run `python embedded/pac.py /path/to/esp32c3-0.28.0.crate` for a second check that reads the Rust implementations. The selector reads the field documentation only. This second pass extracts the actual expression passed to each reader constructor. It recognizes only the observed masks, shifts, narrowing casts and Boolean comparisons. Z3 found no difference between any of the 100 expressions, the scalar ports and the documented fields for any 32-bit snapshot. This comparison trusts the small expression parser and the solver. It does not model register access or reader wrapper behavior.

## Five applications

The [applications](apps/README.md) exercise different algorithms using five of these readers. They process **20,799 events per ISA** in QEMU. Use the following commands after setup.

```sh
python embedded/apps.py
python embedded/check_steps.py
python embedded/package_apps.py
```

| Application | Events per ISA | RV32IM text bytes | RV32IMC text bytes |
|---|---:|---:|---:|
| UART framing and checksum | 4,107 | 256 | 182 |
| Pulse counting and duration | 4,358 | 256 | 180 |
| Brightness ramp | 4,102 | 256 | 184 |
| CAN backlog alarm | 4,123 | 268 | 190 |
| DMA stall watchdog | 4,109 | 280 | 184 |

Each run includes a directed trace followed by 4,096 seeded events. Independent Python models check every output word. Empty streams and all seven incomplete final-record lengths are tested separately. The [application archive](applications.zip) includes all ten binaries, generated Rust, result ledgers, decoded instructions and Lean correspondence modules with audits.

For each linked state-update symbol, RV2Lean checks the instruction bytes and proves state correspondence with the lifted blocks. A separate bit-vector interpreter follows every branch of these acyclic leaf functions. Unsupported operations and unexpected register accesses fail the check. Z3 checks the output against both the parsed Rattle expression and a separately specified transition for every prior state, event and raw snapshot. It also discharges the reader-to-step input restrictions and source safety obligations. All ten counterexample queries were unsatisfiable. Deliberately flipping the low bit of each return yielded ten counterexamples.

The interpreter and Z3 are trusted for this functional step result. The Lean machine correspondence is a distinct result. Neither proof covers the assembly driver, system calls, relocation of the standalone reader proof, unbounded execution of the stream loop, physical peripherals or real-time behavior.
