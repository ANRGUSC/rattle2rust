# Interactive equivalence of paired RV32 binaries

[Ten direct application pairs](results.json) pass a Lean bisimulation check over 2,350 reachable state pairs and 4,604 reply or scheduling choices. This uses the independent C++ and Rattle-to-Rust entry points of the [paired study](../finite/). Every check also detects replacing the translated entry with an immediate return.

[RV.lean](RV.lean) executes the actual linked code words. It uses [Image.decode](../image/Image.lean), separate registers and byte memories, aligned accesses, a 2 KiB stack per invocation, and a concrete calling convention. When both programs have reached a device call, they must agree on the operation, both arguments and the allowed replies. Every reply leads to a new pair that must satisfy the same condition. Handler returns expose the projected C++ globals and all 128 port words, including unused zeros. The environment can then choose polling or a registered callback. A mismatch, invalid access, unsupported instruction, or more than 4,095 internal instructions without an observation rejects the certificate.

[Agreement.lean](Agreement.lean) proves agreement for every finite interaction prefix. The number of interactions has no bound. A busy loop with repeated calls can continue forever. For example, MinimalDiagnostics permits any sequence of status codes 0 through 6. CIBoardsTest can see any number of wire bytes, including a device that never reports empty. Serial and bus byte values vary independently at each read. Touch readings use the explicit seven-value alphabet, roles have five values, and other service choices are listed in the executable alphabet. Only completed handlers can be interrupted by the scheduler in this experiment.

Exploration uses a hash set. The theorem separately checks initial membership and full closure by equality, independently of the hash table. The general proof uses propext and Quot.sound. Concrete instances use native_decide. Assumptions include the ELF loader and symbol extraction, the freestanding C++ adapters, fixed zero initial and caller-clobbered registers, normalized labels, atomic services with no hidden memory writes, and the correctness of the modeled ISA. The result concerns paired executables under that ABI. Full C++ language semantics, the complete SDK and physical timing remain open.

## Recheck

Build the paired ELF files first with the [pinned toolchain](../image/README.md#reproduction). From the repository root run the following.

```sh
bash programs/finite/check.sh
bash programs/io/check.sh
```

Each input must match the earlier loadable-section digest. The generated build/io directories contain the extracted executable text, data sections, symbols and Lean instance for each application.

## Composing programs

[Schedule.lean](Schedule.lean) proves a single interaction theorem for any family of certified applications. [compose.py](compose.py) instantiates it with all 17 distinct binary pairs, including the ten above, the [RMT applications](../pulses/) and the [four event examples](../events/). This checks a combined 5,769 reachable pairs and 10,495 transitions. The empty template contributes two pairs and two transitions.

An arbitrary scheduler can select any application instance after each request or return. The scheduler and shared environment may use the full history to select the next instance and any admitted reply. Each instance owns its memory. Every finite prefix gives the same complete observations, replies, order and final environment state on the two sides. No fairness or fixed time bound is assumed. A callback can begin at a handler return. Shared-memory races and preemption inside an instruction or an atomic service are outside this theorem.

After the three individual suites run the following commands.

```sh
export LEAN_PATH=$PWD/build/io
lean -o build/io/Schedule.olean programs/io/Schedule.lean
python programs/io/compose.py
```

The generated Campaign.lean binds each result to its extracted ELF model. It recomputes the entire closure check for every member of the 17-element family, then applies the general scheduler theorem to any selection including repeated instances.
