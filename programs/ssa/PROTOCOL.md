# Typed application translation

Keep the [original manifest](../frozen.json) and all 100 indices. Develop on 1–80. Freeze the first translator and environment before running 81–100 and retain first failures. This is a follow-up on a previously exposed split. The empty control stays at 9. No substitutions or edits to sketch text.

Start with unmodified C++ and the pinned headers, before RV32 instruction selection. Lower typed LLVM functions, calls, data dependencies, control and memory into compatible Rattle source. Neither the existing guest-machine interpreter nor the per-PC translations may provide application logic or expected calls. Check syntax with the pinned AnTT grammar. Compile the port for RV32IM and RV32IMC. Compare to a separately code-generated C++ execution, including device requests and application state. Exercise changed implementations as negative controls. Retain any partial traces, omitted behaviors or unsupported operations as explicit limitations.

Report the IR route separately from handwritten and source-level ports, instruction validation, native firmware and hardware measurements. The LLVM frontend, runtime, device model and observed profiles are assumptions. Passing a finite test is insufficient for an unrestricted L4 result.
