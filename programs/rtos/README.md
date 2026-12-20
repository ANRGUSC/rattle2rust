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

For any positive availability cap below 256, a productive action exists until the system drains. Every productive action decreases a natural-number rank. This gives a finite draining schedule. It gives no guarantee for an unfair scheduler that never takes a productive action.

[emit.py](emit.py) extracts the guard and payload limit from optimized RV32 LLVM for the original task under the [call interface](../finite/queue.cpp) and the full command tree from the Rattle port. [Bridge.lean](Bridge.lean) proves the guard agrees with the model and the compiled Rattle handler consumes exactly the availability and delay operations for any number of idle polls with the same nonnegative signed-int backlog divisible by 256. The [paired binary checks](../finite/) address individual task iterations. The model's atomic operations and the extraction remain assumptions. The FreeRTOS scheduler, physical UART and ESP32 timing are outside the proofs.

## Reproduce

Use the [pinned environment](../image/README.md#reproduction). The first command checks generated terms and theorems. The second builds the original and translated tasks and boots a disposable flash copy.

```sh
bash programs/rtos/prove.sh
python programs/rtos/check.py
diff -u programs/rtos/results.json build/rtos/results.json
python programs/rtos/check.py --capture build/rtos/uart.log
```

The capture check is offline. It can check a board log independently against the committed identity and records, but cannot establish its origin. No physical board was attached.
