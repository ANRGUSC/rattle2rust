# Two linked call paths in the optimizer firmware

The expanded `shape.elf` contains two different uses of `lower_row`. Both transfer its return value to the second argument of `is_pair`. One uses an ordinary call and one uses a tail call after restoring a stack frame. [Edges.lean](Edges.lean) proves both transfers from the linked instruction bytes. The theorems quantify over all 32-bit register contents and every stable word memory at the indicated entry PCs.

| Function | First PC | Bytes | Instructions | Boundary |
|---|---|---:|---:|---|
| `was_loaded_alone` | `0x4038175e` | 40 | 14 | call `is_pair` or branch to `0x40381716` |
| `is_parted` guard | `0x40381282` | 48 | 16 | return from two abstract calls or reject at `0x403812e0` |
| `is_parted` tail | `0x403812b2` | 46 | 19 | tail-call `is_pair` or branch to `0x403812e0` |
| `lower_row` | `0x40381f1e` | 10 | 4 | return through the actual link register |

The 144 distinct bytes (53 instructions) include the shared helper once. Both paths end before executing the first instruction at the `is_pair` entry, `0x40380d7e`, or at the indicated rejection target.

## What follows from the bytes

Write `pick(row, high)` for saturating subtraction of one when `high` is nonzero and the unchanged row otherwise. All register and memory names below refer to the respective starting state.

* **Ordinary call.** `loaded_execution` proves that the call happens exactly when `a0 < 2²¹`, the low bit of the word at `sp + 16` is set and `t3 = a7`. The pair arguments are `s0` and `pick(a0, mem[sp + 12])`. The link is `0x40381786` and the stack pointer is unchanged. Otherwise the rejection branch reaches its boundary with `a1 = 0`.
* **Tail call.** `parted_execution` proves that a zero `a0` reaches the rejection boundary. When `a0` is nonzero the pair arguments are `s2` and `pick(s0, s1)`, even though the epilogue overwrites the saved registers. The link comes from `mem[sp + 44]` and the stack pointer advances by 48 bytes.
* **Contract composition.** `loaded_edge` and `parted_edge` project the index equalities from these execution results. The ordinary call checks capacity within its own window. At the tail window alone the incoming row in `s0` can be arbitrary. [Guard.lean](Guard.lean) connects the earlier check to that tail.

## Where the tail-call bound comes from

Starting at `0x40381282`, `guarded_execution` loads the row from `mem[a2 + 132]`. If the row is at least 2²¹, the branch reaches the rejection target before making any call. Otherwise the theorem records both call sites, including arguments and return links.

| Target | Arguments from the starting state | Normal return PC |
|---|---|---|
| `words_below` at `0x403800c4` | `mem[a0 + 12]`, row | `0x403812a0` |
| `was_loaded_alone` at `0x40381494` | `a0`, `a3`, low bit of the preceding result | `0x403812b2` |

The theorem assumes both callees return normally to their respective links, preserving `sp` and registers `s0` through `s11`. Every caller-saved register can take any value on each return. The memory read by the final epilogue may differ arbitrarily from the starting memory. The proof makes no claim about the correctness of the restored return address in that memory.

The second return value controls the branch to the tail call. Whenever execution reaches `is_pair`, `guarded_edge` identifies its index with `pick(row, low bit of words_below result)` and proves the input row was below capacity. The model executes `lower_row` from bytes. It abstracts the two intervening calls, including the body of `was_loaded_alone` whose later call window has its own separate theorem.

## Why capacity alone cannot guarantee normal return

[Calls.lean](Calls.lean) evaluates linked RV32 instructions from both callees with explicit stack stores and memory reads. Two Lean counterexamples reach Rust panic entries despite a row below 2²¹. They concern malformed inputs allowed by the caller window's arbitrary memory model. They do not claim these inputs satisfy the original Rattle invariants.

| Entry | Input | First failure boundary |
| --- | --- | --- |
| `words_below` | Row 16 and `ninsts = 17` in the 16-slot firmware representation | 38 instructions reach `panic_bounds_check` at `0x40381a92` |
| `was_loaded_alone` | The address argument points to a first word of `0xffffffff` | 25 instructions reach `panic` at `0x40381ace` |

The checker locates the two panic symbols, checks the full callee bodies against their digests, and extracts little-endian instruction data directly from the ELF. It rejects a one-bit change at each callee entry. The panic theorems stop at the function entries. They make no assumption about the behavior of the handlers.

## Return proofs for arbitrary register and memory values

[Returns.lean](Returns.lean) specializes the same decoder to three classes of inputs. These theorems place no constraint on initial stack pointer, link or saved registers. They use the interpreter's total word memory and assume successful accesses.

- `words_zero` proves that `words_below` with row zero returns zero in 25 instructions for every initial memory and function argument. It executes all eight stack spills and reloads, even when the 32-bit stack arithmetic wraps.
- `words_outside` covers every nonzero row below 2²¹ when the function length is at most the row. The function returns zero in 41 instructions below row 64, or 42 otherwise. The comparison uses the length as it appears after the eight spills.
- `alone_stale` proves that `was_loaded_alone` returns false in 43 instructions when the first address word differs from the panic sentinel and the requested version exceeds the newest table version. The comparison covers the whole unsigned 64-bit value, including equal high words. The hypotheses refer to values read after the thirteen stack spills, even if the inputs alias those slots.

All three conclusions include the real return PC (the incoming link with bit zero cleared), restored stack pointer and all twelve preserved registers.

## Complete normal return proof for `words_below`

[Words.lean](Words.lean) discharges the first call's ABI requirement for **every** row below 2²¹ whenever the function length read after the prologue is at most 16. This is the array capacity of the firmware's `Func`. The theorem quantifies over all other register values and all word memories satisfying that length condition. The panic example above explains why a representation invariant is necessary.

For the in-range loop, the number of remaining rows decreases by one. Lean tracks both the accumulated count and the remaining byte distance, which is 80 times the number of remaining rows. Each comparison can finish the scan early. The proof checks the instructions and both branch successors through the body, and shows that they preserve the fields needed for termination and register restoration. The array bounds panic is unreachable under the stated conditions.

The `words_abi` theorem produces a finite execution and its final register and memory state. The return PC is the incoming link with bit zero cleared, `abiReturn` leaves the actual result registers unchanged, and the result is at most the input row and at most 15. The final memory equals the original memory with exactly the eight prologue stores applied. This proves the smaller firmware's numerical bound and the original upper bound of 64. It does not specify which adjacent loads are paired.

## From the capacity guard through the actual calls

[FirstCall.lean](FirstCall.lean) starts at the linked capacity check at `0x40381282`. Its results use the same instruction interpreter as the callee proofs.

* `capacity_reject` shows that an oversized row reaches `0x403812e0` in three instructions, with unchanged memory and `a0`.
* `first_call` handles every admitted row under the 16-slot length condition above. It runs the first ten instructions, all of `words_below` and the next six instructions through the second JALR. At `0x40381494`, the three arguments are the original `a0`, original `a3` and the low bit of the **actual** return value at `0x403812a0`. The theorem also checks the link, stack pointer, saved row, parity and function pointer, and the exact contents of memory after the first call.
* `stale_guard` runs both calls through the final rejection branch without assuming either return. It covers an admitted row, a function length at most 16, an address word different from the panic sentinel, and a requested version newer than the table. All these conditions refer to the **initial** state. The seven memory words used for the length and lookup must lie outside the 52 bytes below the incoming stack pointer. The proof checks that the spills preserve them even with wrapping addresses. Execution reaches `0x403812e0` with `a0 = 0`, the original stack pointer and all memory outside that interval unchanged.

## Following the first table lookup

[Lookup.lean](Lookup.lean) follows `was_loaded_alone` when the requested version is at most the newest table version. The address word must differ from the panic sentinel. At callee entry the hypotheses refer to memory after the thirteen register spills.

The field at `table + 1416` gives the bucket count. The theorem `bucket_size` proves that the unsigned mask computed by subtracting one is at most 63 exactly when the count is between 1 and 64. For this range, `alone_selected` executes the linked hash instructions for arbitrary keys and proves the selected index lies within the active range. No assumption about the hash result or a power-of-two count is needed.

| Instruction count from callee entry | Result in the machine model |
| --- | --- |
| 72 or 73 | Reach `0x4038158a` with the computed index in `a3` and the table pointer in `s9`. |
| 86 or 87 | Compare the low 21 bits of the selected bucket word against the cutoff. The cutoff is the word at `table + 1424` when both halves of the versions agree and zero otherwise. |
| 103 or 104 on rejection | If the head is at most the cutoff, return false to the incoming link with bit zero cleared. Restore the stack pointer and all twelve saved registers. |

If the head exceeds the cutoff, the proof reaches the chain search at `0x403815b8`. It does not assume that the chain terminates. The first comparison is proved even if other buckets hold live entries.

The theorems `alone_empty` and `alone_excluded` cover every version when all active heads are zero or at most the applicable cutoff, respectively. The caller theorems `empty_guard` and `excluded_guard` compose those cases with the full first call, using only initial-state conditions. They use the same length, capacity, sentinel and separation conditions as `stale_guard` and additionally keep the count and active bucket words outside the spill area. The latter proof also protects the cutoff word. Both prove rejection with the stack pointer restored and all memory outside the spill area unchanged.

## Executing the two calls on the shape fixtures

[Closed.lean](Closed.lean) starts at the capacity guard and executes the linked caller, both callees, any nested calls on the path, and the remaining caller instructions up to the rejection boundary or the tail call to `is_pair`. All instructions use one register file and one memory that changes at stores. The instruction interpreter in [Calls.lean](Calls.lean) fetches from the five executable symbols. It has no special return rule for any callee. The script uses the full symbols to fetch instructions. Execution covers only the reached paths.

The command checks all 20 traversals of the guard in the eleven shape cases. Case 0 bypasses the guard. Cases 1 through 10 each reach it twice. The two call results are the count from `words_below` and the Boolean from `was_loaded_alone`, respectively.

| Cases | First traversal | Second traversal |
| --- | --- | --- |
| 1, 3, 4, 5, 6 | (0, 1) | (1, 0) |
| 2 | (0, 0) | (1, 1) |
| 7–10 | (0, 0) | (1, 0) |

The theorem checks both sets of arguments, both links, both return PCs, both results, and preservation of `sp` and `s0` through `s11` across each call. Fourteen traversals finish at the rejection boundary and six reach the tail call. For each tail call Lean checks the function argument, selected index, restored link and stack pointer. [Agreement.lean](Agreement.lean) uses the concrete result and `guarded_execution` to show that the two models give the same boundaries on these entries.

[call_cases.py](call_cases.py) requests one instruction per QEMU translation block. It extracts initial registers and the lengths of the callees and caller tail from the trace. It recovers memory bytes from load destinations and checks consistency with repeated reads and earlier stack stores. Untouched bytes default to zero. These are concrete memory witnesses consistent with the observed loads. They are not full hardware RAM snapshots. The generated inputs contain no theorem bodies. The Lean interpreter derives the observations independently from the loaded instructions and those inputs. The checker also alters `s11` at each return and requires both failures.

For these fixtures the lookup data do not overlap the stack. The trace checker uses the recovered words to predict the index range, head, cutoff, successor PC and early return. All twenty runs reach the selection boundary after 72 instructions. Eleven reject at the first comparison and nine enter the chain search. A negative control flips the low bit of the observed head at that branch while leaving both returns untouched. The checker must reject the altered trace.

The 5,326 instructions across those traversals establish normal return for 40 calls from the guard, including successful and unsuccessful table lookups. The abstract `guarded_execution` theorem retains both call summaries. The separate `words_abi` theorem establishes the first for the admitted length range. For the second, arbitrary live chains beyond the first bucket check still need a return argument. No well-formedness theorem for arbitrary upstream `Walk` values, guarantee of termination for all inputs or general theorem for the rest of `is_pair` follows from this finite check.

## Replay and scope

Run [reproduce.sh](reproduce.sh) with the tools listed in the [pilot guide](README.md). To repeat just this check on the resulting image, run the following from this directory with Lean 4.37.1.

```sh
QEMU=/path/to/qemu-system-riscv32 python3 verify_edges.py /path/to/shape.elf /path/to/lean
```

The verifier uses the symbol table and executable segment mapping, checks both caller windows and the helper against the Lean literals, and rejects three independent one-bit mutations, one in each caller window and one in the earlier capacity shift, while keeping the helper intact. It rebuilds the Lean modules beside the ELF, retains `shape.calls.trace`, `CallImage.lean` and `CallCases.lean`, and writes `edges.audit` and `edges.json`. The `checked_calls` field records the per-traversal results, bucket decisions and counts. The verifier audits 24 Lean results and rejects eleven mutations across the three caller windows, five linked symbols and three trace values. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. A layout or code-generation change requires checking the new address and byte correspondence.

The proof uses a small RV32/RVC interpreter. It models successful word reads through total memory functions, with 32-bit address arithmetic, stable code and no asynchronous events. The original caller windows contain no stores. The concrete callee executions add aligned stack accesses and little-endian byte loads. Abstract calls can change memory. The model leaves address permissions, alignment faults and interrupts outside scope. It does not establish how the earlier optimizer code computed the entry registers or stack words, the behavior inside `is_pair`, or the remainder of either caller. The ELF mapping and literal extraction are Python checks. The instruction semantics and their correspondence with the ISA remain trusted modeling choices.
