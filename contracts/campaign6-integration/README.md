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
