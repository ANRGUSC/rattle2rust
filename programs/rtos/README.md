# Queue under FreeRTOS on emulated ESP32-C3

The [unchanged Queue sketch](../frozen.json) and its [Rattle translation](../apps/Queue.rt) ran in the same ESP-IDF firmware in separate trials. Each trial creates a real FreeRTOS queue of ten 65-byte messages and tasks at the original priorities. A controlled UART supplies bytes. The harness intercepts delays at the end of a trial and records the bytes that the serial print would expose. Each translated task has its own scratch array.

[All 2,050 paired trials](results.json) agreed on 11,438 messages, their echoed prefixes, queue occupancy, full retries, empty receives and the number of bytes read. A second, independent Python check reconstructs every payload and the visible prefix before the first NUL.

| UART input | Paired trials | Result |
|---|---:|---|
| Entire backlog available, lengths 0 through 1,023 | 1,024 | 393,216 total bytes left unread |
| Same bytes in windows of at most 63 | 1,024 | Zero left unread |
| Consumer gated until the queue fills | 2 | Both reached depth ten, retried and drained |

The original producer narrows the available byte count to eight bits before limiting the read to 63. A stable backlog of 257 drains one byte and stalls at 256. A backlog of 256 stalls immediately. The Rattle port preserves this behavior. The windowed experiment changes input delivery only. It leaves both programs and the frozen benchmark intact.

In the first extended run the emulator reported an interrupt watchdog reset with the program counter in the idle wait. The final harness batches hex output and lets the supervisor sleep once per 16 trials. Watchdogs remain enabled. The verifier rejects resets, wrong builds, incomplete logs and any mismatched packet.

## Proof boundary

[Pipeline.lean](Pipeline.lean) proves byte conservation, FIFO order and the NUL-prefix relation across arbitrary finite interleavings of send, receive and print in a model with one producer, one consumer and a fixed initial input. With whole-backlog delivery the initial length divided by 256 is invariant. At idle the unread bytes are exactly the suffix after dropping the initial length modulo 256. A multiple of 256 stalls from the initial state under **every** modeled schedule.

[Rounds.lean](Rounds.lean) proves a finite fairness bound. Each round may repeat actions and choose any order, provided it offers produce, receive and print at least once. After at most three rounds per initial byte, the queue and held slot are empty. For a delivery cap between 1 and 255 inclusive, the completed messages concatenate to the entire input. For whole-backlog delivery, they concatenate to exactly the initial length modulo 256 bytes and the rest is unread. Forever suspending the consumer can still prevent progress.

[emit.py](emit.py) extracts the guard and payload limit from optimized RV32 LLVM for the original task under the [call interface](../finite/queue.cpp) and the full command tree from the Rattle port. [Bridge.lean](Bridge.lean) proves the original guard and width agree with the model and covers repeated idle polling.

[Payload.lean](Payload.lean) and [Tasks.lean](Tasks.lean) execute the extracted Rattle loops for every nonempty payload of at most 63 bytes. Each read, copy, scratch clear and serial write is checked, including stopping at the first NUL. [Schedule.lean](Schedule.lean) constructs concrete service requests and replies for any finite modeled action history, byte input shorter than 2³¹ and delivery cap. Its `compiledSchedules` theorem checks all of the following together.

- The original conservation and queue-order invariants hold.
- Grouping serial writes (operation 869) by consumer event yields the visible prefix of each completed message, including empty prefixes.
- Every compiled event accepts its entire transcript with fuel 96. Every 128-word scratch frame is zero at the event boundary. The proof includes idle waits and full-queue retries.

[Branches.lean](Branches.lean) covers setup, the background task and the empty and error replies of the receive service. For every `k`, failed queue allocation with exactly `k` delay replies exhausts `k + 9` units of execution fuel. In particular, adding more delay replies cannot make that setup path return successfully.

[Ring.lean](Ring.lean) implements the modeled device with a ten-element array, a read cursor and an occupancy counter. `compiledRing` couples each finite schedule to both the logical FIFO and the accepted compiled trace. Every occupied slot contains the corresponding payload, even when the occupied interval crosses index zero. At capacity the read and write cursors coincide. A receive leaves its old cell intact and the next send replaces exactly that cell. `repeatedPayloads` also proves the cursor position, completed messages and echoes after arbitrarily many rounds of equal one-byte messages, including NUL. This array models queue storage and does not specify the FreeRTOS memory layout.

[Callbacks.lean](Callbacks.lean) then passes the same event stream through the separate 32-entry callback server. Every finite interleaving of offers, takes and finishes preserves the order of the stream across observed, buffered and pending events. An offer to a full buffer increments the loss counter and leaves that event at the source to retry. Offers count precisely those losses plus accepted events. The theorem also accounts for the active handler at dequeue, checks scratch frames after flushing it, and partitions output prefixes by delivery status. This policy models a retrying source. It does not assert that hardware reissues a lost interrupt.

The device supplies exactly the modeled replies. In particular a producer with space succeeds, a receive reserves the FIFO head, and consumer calls are serialized together when that consumer resumes to print. A suspended or blocked receive does not complete an event. This construction establishes accepted traces for the model. It does not infer that an arbitrary device, callback or RTOS interleaving satisfies the model. The [paired binary checks](../finite/) address individual task iterations. Extraction, atomicity of the modeled actions, the FreeRTOS scheduler, physical UART and ESP32 timing remain outside the proofs.

## Reproduce

To check the committed extraction and all theorems with Lean alone, run `bash programs/rtos/replay.sh` from the repository root. Set `LEAN` to the Lean executable if it is not on PATH. This skips source regeneration.

Use the [pinned environment](../image/README.md#reproduction). The first command checks generated terms and theorems. The second builds the original and translated tasks and boots a disposable flash copy.

```sh
bash programs/rtos/prove.sh
python programs/rtos/check.py
diff -u programs/rtos/results.json build/rtos/results.json
python programs/rtos/check.py --capture build/rtos/uart.log
```

The capture check is offline. It can check a board log independently against the committed identity and records, but cannot establish its origin. No physical board was attached.
