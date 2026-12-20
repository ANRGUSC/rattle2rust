# Reset, interrupt and speech command handlers

Four frozen programs including the upstream empty control have direct Rattle ports. [Results](results.json) cover 2,058 events and 16,826 calls compared against the unmodified sources under UBSan, lifted Rattle execution and both RV32 binaries. The [interactive proof](../io/) checks 2,585 state pairs with 4,904 edges in the independently compiled RV32IM implementations. Its observations include callback registration, device arguments and state on handler returns. [ports.py](ports.py) implements the four control flows explicitly and extracts the reset messages, command vocabulary and floating-point constants from pinned source data.

| Index | Scope | Assumptions and limits |
|---|---|---|
| 9 | The upstream template makes zero calls. Both binaries return repeatedly. | Empty control, counted separately. Its mutation uses an illegal instruction since immediate return is correct here. |
| 16 | 1,089 pairs of reset causes on host. Each of the four cause queries in the binary model independently admits values 0–31 and the all-ones word. | A deep sleep request restarts setup. CPU1 is a simulated query, even under the C3 preprocessor setting. No second core is assumed. |
| 18 | Checks all 101 binary32 lookup entries, both fade directions, the static flags and wrapping byte counter. Interrupts can repeat any number of times between handlers. | Completion events are supplied by the environment. The model permits bursts beyond the three requested channels. |
| 28 | Seven literal and phonetic phrases, pin actions and recognition modes. All 42 callbacks can repeat arbitrarily. | Four channel indices, all five command codes including unknown crossed with all seven valid phrase indices, wake, timeout and one unknown event. Speech decoding is external. |

The C++ adapters check callback identity. The speech driver dispatches the registered function with the arguments given by each wrapper. Console strings are checked via collision-tested 32-bit tokens. SDK constants are normalized. This is an interface model of non-C3 peripherals as well as C3 functionality.

After [building the interaction checker](../io/), run `bash programs/events/check.sh`.
