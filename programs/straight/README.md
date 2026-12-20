# Straight-line source correspondence

[TouchRead](TouchRead.lean), [SimpleNode](SimpleNode.lean) and [SimpleCLI](SimpleCLI.lean) have source-level checks beyond their [finite tables](../finite/). Each theorem allows any finite sequence of setup and loop invocations, with any 32-bit reply to each operation, including different replies at different positions. This includes data flow from touchRead or the Thread role lookup to the next print operation.

[Model.lean](Model.lean) defines a small C++ fragment by its exact spelling and meaning under the [device ABI](../finite/abi.cpp). [emit.py](emit.py) checks the original Git blob, preprocesses it with empty SDK headers and separately asks Clang to optimize the original source against that ABI for RV32IM. The extractor accepts a sequence of calls followed by return, with arguments checked against earlier SSA results. It rejects other control flow and unknown operations.

Each instance proves four facts in Lean.

1. Printing the source representation gives exactly the entire preprocessed setup and loop functions.
2. The operation sequence derived from that representation equals the extracted LLVM calls for both functions, including any references to earlier results.
3. The compiled, lifted Rattle handler consumes exactly that sequence and leaves all handler words as specified. Setup resets memory and loop preserves it.
4. The step result holds at every position in an arbitrary finite history by induction.

The three histories theorems use kernel reduction, with propext and Quot.sound in the printed axiom sets. These are results for synchronous services with the stated numbering and argument conventions. They trust the preprocessor, API normalization and extractors. They exclude C++ runtime construction, asynchronous callbacks inside an operation, physical peripheral behavior, exceptions and nonreturning services.

Use the [image toolchain](../image/README.md#reproduction) and run `bash programs/straight/check.sh`. The command regenerates each source, IR and Rattle witness and rejects drift before checking the proofs.
