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
