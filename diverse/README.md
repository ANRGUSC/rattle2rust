# Frozen six-category benchmark

The cohort is fixed before implementing ports or changing the translator. Each row identifies one upstream routine, its source file, a one-based line and a specific computational task. Sources are release URLs with SHA-256 pins. We chose these functions manually for variety, independently of test outcomes. There are no generated variants or peripheral getter families. Keep failed rows in the denominator and report both targets separately.

The unit is a bounded Rattle port of a computation from an embedded library. Vector functions use the stated small lengths. A stateful function can contribute a decision or a projected next state. The sample does not measure compilation of an unmodified C or Rust library, general memory safety or concurrency. Separate source provenance, contract satisfaction by the port, translation, emulator checks, machine correspondence and functional verification. In particular a proof about a port cannot establish the original implementation's equivalence on its own.

## Results

The [selection](benchmark.tsv) was frozen in `85a3c4e`. All 100 source references resolved to the named symbols on the specified lines in 51 [pinned files](sources.json). The two target columns count ports that compiled, ran in both emulators, passed Lean machine correspondence and satisfied the separate symbolic return check.

| Family | Frozen | Port contract | RV32IM | RV32IMC |
| --- | ---: | ---: | ---: | ---: |
| Signal processing | 18 | 18 | 18 | 18 |
| Control and conversion | 16 | 16 | 16 | 16 |
| Networking | 17 | 17 | 17 | 17 |
| Scheduling and time | 17 | 17 | 17 | 17 |
| Buffers and queues | 16 | 16 | 16 | 16 |
| Data structures and geometry | 16 | 16 | 16 | 16 |
| Total | 100 | 100 | 100 | 100 |

Each emulator ran 96 input vectors per image, giving 19,200 comparisons per emulator. Aggregate text size for the standalone functions was 4,656 bytes on RV32IM and 3,366 bytes on RV32IMC. These figures exclude callers and firmware. Two networking routines initially required external lookup tables. Rattle2Rust now emits small packed lookups and rejects unexpected allocated sections in leaf images.

[Per-image results](results.json) identify each ELF by SHA-256. The [archive](certificates.zip) includes the binaries, generated Rust, Lean modules, axiom reports, decoded operations, run counts and solver outcomes. The SMT results require replay to check them independently.

## Scope and trust

Developers wrote the [ports](src/) and [mathematical contracts](specifications.py) by hand after selection. The translator operates on the ports. The original libraries were used for reference. A shared misunderstanding of an upstream routine could pass both checks. Use these results to assess the supported subset on this fixed study, with no estimate of unseen coverage.

* Each function takes up to three unsigned 32-bit words. The contract parameters follow the port signature in order. Packed vectors put lane zero in the low bits. Signed Q7 and Q15 lanes use two's complement. Dot products retain their full accumulator. The PID returns a saturated output and omits the state writes.
* Servo angle mode clamps at 180 degrees. ADC and PWM conversions assume the listed resolutions and clocks. Network fields use numeric values in network order. The TCP estimator packs the updated RTT and deviation in low and high halves and omits the counter reset.
* Timing and scheduling routines model finite decisions with selected flags and wraparound rules. For instance `timeout` packs an overflow change into bit 31 of the wait. Buffer and container models assume valid states for interpreting upstream behavior, including occupancy within capacity, valid heaps and representable nonzero indices. Fixed capacities, masks, clamps and missing-value sentinels make the scalar functions total even on other inputs. Their outputs on those inputs have no upstream guarantee.

The pinned AnTT grammar accepted all six modules. The grammar check covers syntax only. [check.py](check.py) asks Z3 for a violation of the port's arithmetic safety guards or a disagreement with its contract over **all input words**. A separate query compares the symbolic port with the return register of the [acyclic RV32 interpreter](machine.py) at a normal ABI return. The checker generalizes products only after proving operand equalities, and proves any needed product bounds before using them. A timeout fails the check.

Lean checks the image and lifted state transitions. [binding.py](binding.py) matches bytes, addresses and decoded instruction sequences to the Lean validator inputs. The Python semantics, solver and this connection between tools remain trusted. There is no single Lean theorem from the original library to the return value, or native AnTT postcondition proof for this cohort. The [translator pilot](../pilot/) concerns the original 14 functions.

## Replay

Run from the repository root on Linux with the prerequisites in the main README and qemu-riscv32. The first archive command checks consistency without rerunning proof tools. The remaining commands rebuild from the ports. The provenance check downloads the reference sources separately.

```sh
bash scripts/setup.sh --with-rattle
source .venv/bin/activate
python diverse/archive.py
python diverse/provenance.py
python diverse/images.py grammar
python diverse/images.py build
python diverse/images.py run
python diverse/images.py prove
SOLVER_MS=600000 python diverse/check.py
python diverse/archive.py --write
git diff --stat -- diverse
```

The proof and run stages need built images. The solver stage also needs the decode records from the proof stage. Append a category such as `signal` to an images or solver command for partial runs. The default main solver budget is 120,000 milliseconds per query. The recorded replay allowed ten minutes per query. The final archive command replaces the local evidence and requires all categories. To check sources offline, pass a directory to the provenance script with raw files named by source key and crate members at the specified paths.
