# Rechecking the recorded binaries

The index maps a function and architecture to the strongest archived result and the Lean module proving it. The corresponding ELF lives in elf/ with the same key and the .elf suffix. Locate the declaration in the matching JSON report. The compiler follow-up is split between held/ for the original five functions and expanded/ for five additions. Batch filenames use the first member and the batch length. A module may contain additional proofs superseded by stronger entries in the index.

For example, inspect external/Cert_has_flag_rv32imc.lean and its sibling .audit, elf/has_flag_rv32imc.elf and the has_flag entry in ../results/external.json. Read the machine theorem, extracted scalar, and the separate source and satisfies statements. Inspect the original fragment and compare the encoded precondition with the source. A kernel check cannot perform that last review for you.

Run the following from the project root after installation.

```sh
.venv/bin/python scripts/check_evidence.py
.venv/bin/python scripts/check_evidence.py --kernel
```

The first command validates every entry against archived audit logs, addresses, byte literals, digests and theorem names. The second invokes the Lean kernel again on each selected module. It writes temporary outputs outside the archive. Files were checked during generation. The fast archive pass is recorded in results/evidence.json. Its kernel_rechecked flag indicates whether that pass also ran an additional kernel check.

State, scalar and application evidence overlap. Raw dev-proof files record the completed prefix at three offsets. The limit is the requested upper bound. Count rows for the actual progress. Overlapping state passes avoid a gap at the end of the development set. The commit in each batch file is the checkout at the last checkpoint and can change during a long run. Treat archived module text and image bytes as authoritative. The .audit logs may include historical absolute source paths and harmless deprecation warnings.
