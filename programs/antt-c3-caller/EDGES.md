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

The 5,326 instructions across those traversals establish normal return for 40 calls from the guard, including successful and unsuccessful table lookups. Other inputs retain the explicit ABI assumptions of `guarded_execution`. No well-formedness theorem for arbitrary upstream `Walk` values, guarantee of termination for all inputs or general theorem for the rest of `is_pair` follows from this finite check.

## Replay and scope

Run [reproduce.sh](reproduce.sh) with the tools listed in the [pilot guide](README.md). To repeat just this check on the resulting image, run the following from this directory with Lean 4.37.1.

```sh
QEMU=/path/to/qemu-system-riscv32 python3 verify_edges.py /path/to/shape.elf /path/to/lean
```

The verifier uses the symbol table and executable segment mapping, checks both caller windows and the helper against the Lean literals, and rejects three independent one-bit mutations, one in each caller window and one in the earlier capacity shift, while keeping the helper intact. It rebuilds the Lean modules beside the ELF, retains `shape.calls.trace`, `CallImage.lean` and `CallCases.lean`, and writes `edges.audit` and `edges.json`. The `checked_calls` field records the per-traversal results and counts. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. A layout or code-generation change requires checking the new address and byte correspondence.

The proof uses a small RV32/RVC interpreter. It models successful word reads through total memory functions, with 32-bit address arithmetic, stable code and no asynchronous events. The original caller windows contain no stores. The concrete callee executions add aligned stack accesses and little-endian byte loads. Abstract calls can change memory. The model leaves address permissions, alignment faults and interrupts outside scope. It does not establish how the earlier optimizer code computed the entry registers or stack words, the behavior inside `is_pair`, or the remainder of either caller. The ELF mapping and literal extraction are Python checks. The instruction semantics and their correspondence with the ISA remain trusted modeling choices.
