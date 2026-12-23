# Campaign 6 integration checkpoint: typed MIR to RV32

This branch combines the initial MIR and machine-checker commits without
rewriting either history.

* `lowerWord_sound` and `lowerFlag_sound` establish the semantics of the
  shared total 32-bit fragment.
* `lowerTerm_sound` proves the normalized MIR executes to the shared pure
  expression for every admitted input register valuation.
* `mir_to_elf` uses MIR normalization correctness and the path-complete
  machine certificate to show exact accepted leaf ELF execution equals the
  typed MIR interpreter. It requires a successful lowering, a successful
  exact-byte certificate and a universally proved expression equality.
* `mir_contract_to_elf` carries the source/MIR contract to a corresponding
  AnTT contract for every input satisfying its precondition.

The input layout maps MIR parameter locals to machine registers. Unmapped
word variables and flag variables reject; normalized bound flag expressions
are supported. Strict arithmetic, fault nodes and unsupported operations
reject rather than silently erase possible faults. A force node is erased
only after its expression lowers to the shared total fragment. Controls
exercise arithmetic, a branch, an unmapped local and an overflowing dead
assignment.

This is a reusable **conditional theorem** in Lean's typed MIR and bounded
RV32 leaf-machine models. It is not a proof of the whole upstream compiler,
unrestricted MIR, boot/return-address execution, or complete ESP32 firmware.
The integration fixture must bind exact upstream MIR export and linked ELF
bytes and discharge expression equality; these are explicit obligations.

The CI audit builds both imported proof kernels before checking the bridge,
and rejects nonstandard axioms for the named bridge and control theorems.

## Concrete compiler-produced fixture

`LinkedChoose.lean` imports the **generated** `Choose` module produced by the
pinned Rattle MIR decoder/replay. The live workflow first re-emits and checks
the exact `crate.rtb` from the project fixture using the upstream compiler (not a manually written MIR AST).
The same project fixture source is compiled with Rust 1.90.0 after removing three Rattle
attributes and exporting the `choose` function via the C ABI; no function
body changes. This specialized transparent adapter is not the general
Rattle2Rust source parser. The resulting leaf ELF is embedded by reading its
actual binary bytes in Lean and certified with fuel 32. The branchy MIR
lowers to a conditional expression; the optimized machine code instead
uses a branchless mask. The equality is proved for every 32-bit input pair
using ordinary bit-vector lemmas, without a native proof axiom.

Local checked results: `Choose.every_register_file`, `Choose.every_structured_input` and `Choose.all_inputs`
establish the same typed MIR return value (including structured block/exit semantics) and the independently stated
mathematical conditional result at the return register for every input
register valuation. The fresh linked ELF reference SHA-256 is
`5536d08c2ab4302c9bfab20ed6ae156aebc4988008f723cf72391cb9b6a8bede`.
69 independently evaluated QEMU cases passed. An XOR-to-OR mutation in
the actual ELF rejects at the certificate proof. CI records the fresh
source, compiler, ELF and mutation digests and checks the fresh ELF itself;
it does not substitute an archived proof image.

The compiler, Rattle export wire decoder and typed AST adapter remain
trusted for source-to-MIR semantics; their pinned identity and byte replay
are evidence, not a kernel proof of the exporter/compiler. No physical
ESP32-C3 hardware or general memory instructions are covered here.

The concrete fixture has a totality attribute, not an AnTT requires/ensures clause.
The generic contract theorem therefore remains conditional; a future fixture
must instantiate it with an actual compiler-elaborated AnTT contract.
