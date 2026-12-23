# Measure real upstream Rattle MIR coverage on the frozen roster

This companion evaluation measures the pinned compiler's actual packed MIR
bodies for the exact six source modules of the 80/20 roster. It uses the
existing Campaign 6 typed MIR adapter and Lean semantics without widening
their acceptance criteria on held-out cases.

The reported stages are independent from the scalar front-end to RV32
benchmark: original compiler export, named body lookup, adapter acceptance,
and kernel-checked structured-to-normalized equality (including fault
behavior). A successful normalization theorem is not a proof of the
application's intended property, the upstream compiler or wire adapter, or
the application's machine code. Unsupported programs remain in the
denominator, with exact rejection reasons; a successful compiler export
alone never counts as machine verification.

Development compiles all six unchanged modules as a unit, since modules
contain both splits and shared helpers. It interprets and checks only the
80 development functions. The 20 held-out functions are evaluated only after
the evaluator and pinned proof implementation digests have been frozen;
the original corpus is historical, not externally unseen. The held-out run
checks the development report's implementation and source/roster bindings.

The dedicated CI uploads the actual compiler artifacts, exact source
snapshots, per-function reports, manifests and Lean audits.
