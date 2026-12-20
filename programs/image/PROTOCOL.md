# Compiled application study

Keep the [second hundred](../frozen.json) fixed at SHA256
`e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76`.
Use the original indices 1–80 for development and 81–100 for evaluation.
The earlier graph study has already exposed the evaluation set. Preserve first
attempt failures and identify any later repairs. No substitutions or edits to .ino files.

This experiment explores an additional route to executable semantics. Compile
the original C++ for RV32IM with Espressif headers and explicitly modeled
external symbols. Translate the application code, including branches, loads,
stores and calls, for execution through Rattle. Compare executions against
the original compiled C++ with QEMU. Test negative controls and record
instruction coverage separately from translation coverage.

Report each boundary separately. A relocatable object is not a firmware build.
A successful comparison is evidence only for the tested inputs and steps.
An instruction-level proof assumes compiler output and the stated environment.
Report empty programs, unsupported instructions, unresolved device behavior,
timeouts and partial traces. Do not add these counts to the high-level port or
whole-application L4 scores. No hardware claims without board observations.
