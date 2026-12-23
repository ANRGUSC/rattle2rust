# Campaign 6: compositional scalar CFG correctness

Campaign 5 proved straight-line accumulation with two registers. Campaign 6
proves a reusable, path-complete, fuel-bounded translation-validation theorem
over a general register-based immutable RV32IM leaf fragment. The theorem
quantifies over arbitrary decoded programs, control-flow graphs, input register
files and mathematical source expressions; it is not limited to a list of
fixture functions.

- **`Symbolic.lean`**: actual RV32IM word decoder, ELF32 segment binding,
  separate concrete register executor and symbolic CFG evaluator,
  `symbolic_correct` and `certified_elf`. It admits supported integer arithmetic,
  bitwise arithmetic and shifts, unsigned comparisons, immediate constants,
  conditional branches, direct jumps, and return. Destination writes are
  restricted to caller-clobbered registers. The input-zero register is modeled
  as hardwired zero.
- **`Source.lean`**: independent typed u32 expression interpretation and exact
  canonical source-text recognizer; `source_elf_correct` binds its text and
  machine ELF to a proved expression-equivalence obligation.
  `composed` / `composed_every_return` lift contract correspondence and source
  proof to the machine return; `composed_partial` permits a separate
  `Option W` source/MIR semantics that might fault outside its precondition.
- **`replay.py`**: compiles ten canonical Rattle fixtures through the actual
  existing Rattle2Rust frontend, pinned Rust 1.90.0 and RV32IM link, including
  genuine conditional control flow, nested branches, three operands, multiply,
  immediate construction, shifts, and an expressly modeled pre/postcondition.
  The kernel reads the entire linked ELF itself, validates its selected bytes,
  rechecks each generated certificate by reduction, and proves each
  certificate's semantic equality to its mathematical source expression for
  **all input values** (and arbitrary unrelated initial general registers).
  QEMU runs independent Rattle interpreter vectors on identical code bytes at
  the linked ELF address; these are additional test evidence, not premises of
  the Lean theorem. The generated report records source, Rust and ELF SHA-256,
  decoded code length, number of encoded branches, QEMU counts and expressions.
- **`Controls.lean` and generated controls**: reject illegal writes (RA/SP),
  unsupported instructions (including memory operations and ECALL), malformed
  branch targets, escaped windows, cyclic control flow without an accepted
  finite path, malformed ELF, mutated code, incorrect certificates and
  mismatched source text.
- **`StaticLoop.lean`, `replay_loop.py`**: a second generic path explorer
  prunes a branch only if its input-independent comparison value is proved
  by `closedEval_correct` and `knownCmp_correct`. This permits fixed-count
  cyclic machine CFGs with explicit fuel. The exact canonical counted-loop
  source is interpreted by an independent mathematical fold. Two compilation
  paths are checked: the existing Rattle2Rust frontend (which unrolls the
  loop) and a transparent Rust attribute-erasure/ABI export of the same loop
  body, which produces a real backward branch. All accepted linked ELF
  certificates prove the same fold for every u32 input, with independent QEMU
  checks, and static-cycle rejection controls for the baseline and insufficient
  fuel. The body-preserving direct Rust route is explicitly not a general
  Rattle-to-Rust compiler claim.
- **CI**: `.github/workflows/campaign6-composition.yml` installs pinned Rust
  and Lean, clang-19 and QEMU-user; uploads exact replay source, Rust, ELF,
  QEMU assembly, audit and JSON. The audit fails closed for missing theorems or
  nonstandard axioms.

## Run

Install Rust 1.90.0 with `riscv32im-unknown-none-elf`, Lean 4.37.1,
clang-19, QEMU-user (`qemu-riscv32`) and Python 3.11+:

```bash
python -m venv .venv
.venv/bin/pip install -e .
LEAN=lean .venv/bin/python contracts/campaign6/replay.py /tmp/campaign6-proof
LEAN=lean .venv/bin/python contracts/campaign6/replay_loop.py /tmp/campaign6-loop-proof
```

The output directory must not already exist. A successful local replay using
Rust 1.90.0, Lean 4.37.1 and QEMU-user passed 680 trials / ten exact linked
ELFs / seven encoded conditional branches (the local QEMU runner was assembled
with Rust's integrated assembler; CI uses clang-19). Required theorem axioms
were checked against the explicit allowed Lean foundational list.
The counted-loop replay adds 384 QEMU trials over six linked ELFs (3-, 8-
and 32-iteration programs under each compilation path), including three
actual cyclic machine CFGs with a backward branch. All six equivalence
proofs use kernel-checked bitvector algebra with only foundational axioms.

## Exact claim and limits

The machine decoder selects the only immutable RX segment of an aligned
ELF32 little-endian RISC-V executable, starting at its entry. The concrete
model uses **word-indexed PC within this window**, executes only admitted
non-memory operations, and returns the value of ABI register a0 at the exact
RET encoding. ABI scope: an uninterrupted leaf call, the whole selected
instruction window immutable, executable and correctly placed, valid initial
register values with arguments in a0..a7, and a legal aligned caller
continuation. It does not model loader/hardware state, interrupts, memory,
faults outside admitted operations, the physical return target, all ISA
instructions, or whole firmware boot. Broad compiler correctness is not
assumed or established.

Both symbolic engines guarantee a finite modeled return within the supplied
fuel bound on every input. The baseline explores both branch sides and rejects
cycles without finite syntactic exploration. The extended engine soundly
prunes only statically determined branch conditions, and accepts counted loops
whose machine counters can be evaluated independently of inputs. It still
rejects input-dependent cycles not exhausted by bounded exploration;
**general cyclic CFG verification and loop-invariant synthesis remain open**.

The source text recognizer covers only canonical u32 leaf expressions.
Contract correspondence must be established explicitly, including the
original AnTT predicate where applicable. Machine/source expression equality
is a separate kernel-checked obligation per fixture; there is no claim of
arbitrary compiler or parser correctness. Original compiler-generated Rattle
MIR and real semantic contract bridge work is developed on separate Campaign 6
branches, rather than inferred from this stand-alone source frontend.
