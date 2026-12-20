"""Follow-up to the original two ABI profiles. Never replaces their evidence."""

from link import scaffold, ELFFile
import struct
from check import run
from collect import *


def response(name):
    # Model synchronous readiness of selected peripherals. No ISR is implied.
    if name == "_ZN10ZigbeeCore5beginE13zigbee_role_tb":
        # _connected in Arduino-ESP32 3.2.1/C6.
        return " li t0,1\n sb t0,117(a0)\n li a0,1"
    if name == "_ZN10ZigbeeCore11addEndpointEP8ZigbeeEP":
        # C6 ILP32: endpoint bound flag, list sentinel and one sensor at address 42.
        return """ li t0,1
 sb t0,48(a1)
 addi t1,a1,52
 lui t2,0x3f
 sw t2,0(t1)
 sw t2,4(t1)
 sw t0,8(t1)
 sw t1,0(t2)
 sw t1,4(t2)
 addi t1,t2,16
 sw t1,8(t2)
 sb t0,8(t1)
 li t2,42
 sh t2,10(t1)
 li a0,1"""
    if name == "_ZNSt8__detail15_List_node_base7_M_hookEPS0_":
        return """ lw t0,4(a1)
 sw a1,0(a0)
 sw t0,4(a0)
 sw a0,0(t0)
 sw a0,4(a1)"""
    if name == "xQueueGenericCreate":
        return " lui a0,0x3b"
    if name == "_ZN12WiFiSTAClass20waitForConnectResultEm":
        return " li a0,3"
    if name == "_ZN10OpenThread15otGetDeviceRoleEv":
        return " li a0,2"
    if name in (
        "_ZN13NetworkClient9connectedEv",
        "_ZN19NetworkClientSecure9connectedEv",
    ):
        # Peer closed the stream after accepting the connection.
        return " li a0,0"
    if name in (
        "_ZNK16NetworkInterface7startedEv",
        "_ZN13ArduinoMatter20isDeviceCommissionedEv",
        "rmtTransmitCompleted",
        "_Z13otExecCommandPKcS0_P15ot_cmd_return_t",
        "xTaskCreatePinnedToCore",
        "_ZN12ESP_NOW_Peer3addEv",
        "_ZN12ESP_NOW_Peer4sendEPKhi",
        "rmtInit",
        "rmtWrite",
        "rmtWriteAsync",
        "rmtWriteLooping",
    ):
        return " li a0,1"
    return None


def inspect(d):
    pcs = set()
    stop = None
    for mode in (0, 1, 2):
        p = d / f"ref{mode}"
        with p.open("rb") as f:
            t = ELFFile(f).get_section_by_name(".symtab")
            lo, hi = [
                t.get_symbol_by_name(n)[0]["st_value"]
                for n in ("sketch_start", "sketch_end")
            ]
            if mode == 0:
                span = (lo, hi)
            if span != (lo, hi):
                raise ValueError("inconsistent text layout")
            events = [
                x[-1]
                for x in struct.iter_unpack(
                    "<33I", p.with_suffix(".frames").read_bytes()[:-393216]
                )
            ]
            pcs.update(pc for pc in events if lo <= pc < hi)
            if mode == 2:
                labels = {s["st_value"]: s.name for s in t.iter_symbols() if s.name}
                stop = labels.get(events[-5])
    return len(pcs), stop


def study(which):
    rows = []
    for i in select(which):
        d = OUT / f"{i:03}"
        scaffold(d, 2, response)
        try:
            entry = run(d / "ref2")
            entry["visited"] = len(entry["visited"])
            coverage, stop = inspect(d)
            if entry["exit"] == "budget":
                raise ValueError("still blocked")
            if entry["exit"] == "nonreturning import":
                if stop not in (
                    "esp_deep_sleep",
                    "esp_deep_sleep_start",
                    "_ZN8EspClass7restartEv",
                ) and not (i == 33 and stop == "abort"):
                    raise ValueError(("unexpected stop", stop))
                entry["terminal"] = stop
            rows.append(dict(index=i, combined_visited=coverage, **entry))
            print(i, entry["exit"], entry["visited"], flush=True)
        except (ValueError, subprocess.TimeoutExpired) as e:
            print("FAILED", i, e, flush=True)
    if len(rows) != len(select(which)):
        raise ValueError("incomplete")
    (OUT / "ready.json").write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    study(sys.argv[1])
