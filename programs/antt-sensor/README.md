# From two Rattle contracts to C3 stores

The integrator combines two channels with a duration. It accumulates the
weighted readings into a 32-bit word. Every input is a u32, including the
starting total. A reading with a zero duration contributes zero. Each sum or
product may wrap. The linked program prints the running totals and an END line.

See [the application certificate](CERTIFICATE.md) for source-to-ELF replay and proof scope.

## Run

Start in a clean Rattle2Rust checkout on Linux x86-64. Install the project in
a venv, the host libraries in [the C3 workflow](../../.github/workflows/antt-c3.yml),
rustup and elan. For the upstream proof stage also supply Bazelisk and a
fresh disposable [upstream checkout](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56)
with the pinned bootstrap compiler installed in `rattle/build/rattle`.
The [source workflow](../../.github/workflows/sensor-source.yml) shows the setup.
The build writes a new example into that checkout and refuses to overwrite it.

```sh
RATTLE_WORKSPACE=/path/to/upstream/rattle PILOT_DEPS="$(mktemp -d)" \
  bash programs/antt-sensor/reproduce.sh
```

Both stages must succeed for this command to write combined.json. The two
workflows also run independently. To reproduce just the machine study with
pinned public inputs and no Bazel workspace, use a fresh output directory.

```sh
export PILOT_DEPS="$(mktemp -d)" TMPDIR="$(mktemp -d)"
C3_PROBE=1 C3_EXAMPLE=1 bash programs/antt-c3-caller/bootstrap-linux.sh
```

The machine replay includes a separate UART backpressure experiment.
All emulator results are software observations. See the
[board instructions](../antt-c3-board/) for physical capture and its limits.

## What to inspect

| Evidence | Meaning |
| --- | --- |
| [Source](src/lib.rt), [tactic](proofs/Lib.antt), [producer](producer.py) | Verify two total functions in the pinned frontend. Record the original MIR calls and compare a changed operator, a stronger precondition and a changed postcondition. Only checked mode requires the Bazel proof objects. |
| [Importer](sensor_contracts.py) | Accept only the two published equations and typed bodies. Remove clauses for the existing backend after extracting Nat predicates. Reject seven altered interfaces or bodies. |
| [Arithmetic](../antt-c3-example/Stream.lean) and [seals](seals.py) | The original arithmetic replay retains 20 declarations and two refused symbols. A second AnTT2Lean revision verifies both permission equations against the same 22 declaration identities. The symbols are metadata. The translation retains explicit path interpretations. |
| [Contract proof](Sensor.lean) | The two iff lemmas characterize all u32 results. The stream starts at any word. The empty stream writes nothing. Splitting at any index preserves the final total and every store. Exact natural arithmetic holds iff the unbounded total is below 2^32. |
| [Loaded proof](../antt-c3-example/Loaded.lean) | The nonempty loop theorem assumes a valid array and initialized registers. The entry theorem uses the twelve linked readings, models stack writes, and reaches the first WFI with 160 ordered UART stores. Both placements must pass. |
| [Receipt](receipt.py) | Recheck source and generated files, image bytes, the primary trace and named audits. A mathematically valid alternative proof bypassing a required contract lemma must fail dependency inspection. |
| [Join](combine.py) | Bind the producer and firmware records to the same source, tactic and upstream revision. This checks two receipts. Rerun the build to re-establish their proofs. |

The trusted boundary includes the pinned source importer, ABI, memory and
instruction models. UART stores do not imply physical delivery. The firmware
loop is generated from the Rattle fold inside a Rust UART harness. The whole-stream specification lives in Lean. No
general equivalence theorem between the Rattle compiler's elaborated
contract language and Lean, or between arbitrary Rust and RV32, is claimed.

## Recheck a downloaded machine run

With the same source revision, installed Python project and Lean 4.37.1, run

```sh
LEAN=/path/to/lean python3 -B programs/antt-sensor/offline.py /path/to/weighted-c3-run
```

The directory must include the relocated subdirectory, both ELF pairs and
the original reports. This rebuilds the machine proof modules in an empty
directory. It ignores shipped compiled Lean modules and never runs a binary
from the archive. It uses the pinned arithmetic Lean source and regenerates the
predicates, typed expressions, sample tables and code bytes. It rechecks
both original and altered emulator traces. Rebuilding the upstream proof objects and measuring
a board require the separate procedures above.

## Replayed sensor inputs

The [original producer run](https://github.com/ANRGUSC/rattle2rust/actions/runs/50841405603)
built the two upstream theorems with the default tactic enabled. The
[producer record](observed/producer.json) identifies the generated goals,
answers, dependencies, type data and exact MIR call targets. The
[combined record](observed/combined.json) binds it to the
[machine proof](observed/receipt.json) from a separate local run.
The arithmetic translation in that run came from the pinned main-branch
study. The seal check compared all 22 item digests against the full native
export. The gate for new runs re-exports the imported dependencies directly.

The [compiler's first run](https://github.com/ANRGUSC/rattle2rust/actions/runs/50838598341)
with the proof directory omitted printed both unsolved return goals. We
retained those [diagnostics](obligations.json) as a negative control.
[The importer](obligations.py) checks the exact input ranges, result
bindings and primitive composition, specializes the printed value equations
to 32 bits and substitutes the intermediates. Lean verifies the resulting
equations agree with the source postconditions. The dependency audit
requires both lemmas on the path to the entry theorem. This supports the two
printed return obligations. It does not decode arbitrary AnTT proof bodies.
The diagnostic text and input identity checks remain trusted.

To check a fresh pair of evidence directories, unpack the producer archive
into `upstream` and point the second argument at the weighted run.

```sh
python3 -B programs/antt-sensor/combine.py upstream/producer /path/to/weighted-run combined.json
```

### Private offline archive

The separate `C3-Verification-Evidence.zip` holds generated artifacts for
the combined record. It omits compiled Lean modules and refers to files
in this checkout by path. Use the Python environment above with Lean
4.37.1 on PATH. Run this command from the repository root.

```sh
python3 -B programs/antt-sensor/archive.py /path/to/C3-Verification-Evidence.zip
```

The verifier checks the pinned ZIP digest, restores the proof objects and
linked images in a temporary directory, recomputes the combined record,
and invokes the offline Lean replay. It compares the compiler proof objects
by identity. Running the compiler again requires the upstream build.

Use `--json` to receive the [versioned replay report](observed/replay.json)
on standard output. Progress goes to standard error. A failed check exits
nonzero before producing a success report. The verifier tests each change
in a disposable directory, requires its specific diagnostic, and recomputes
the combined record after restoring all inputs.

| Replay | What it checks |
| --- | --- |
| Archive and source | Pinned archive digest, original proof object inventory, shared source and proof inputs |
| Linked execution | Two ELF layouts, the single-bit C.ADD to C.MV change in each, four register traces, ABI calls, register mutation, UART bytes |
| Lean | Fresh kernel checks of both layouts and a fresh rejection of a detached contract dependency |
| Separate procedures | Fresh upstream compilation, QEMU execution, physical C3 measurement |

Both original traces have 815 transitions. The dropped-channel controls
have 822 each. All four have 160 UART stores. The report counts 34 audited
claims per layout, including helper lemmas. The seven negative controls
are listed by diagnostic. In particular, the detachment control supplies
another valid proof of the same equality, so passing it requires checking
the proof dependency as well as the conclusion.
