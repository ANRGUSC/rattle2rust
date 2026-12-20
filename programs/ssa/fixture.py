"""RV32 ILP32 stubs. Both implementations get fresh copies of the same device."""

from frontend import manifest
from collect import SDK
import re


def behavior(k, wallclock):
    if wallclock and k in ("time", "gmtime_r", "asctime", "configTime"):
        return {
            "time": "epoch",
            "gmtime_r": "utc",
            "asctime": "date",
            "configTime": "sync",
        }[k]
    if k == "_ZN12WiFiSTAClass10macAddressEPh":
        return "mac"
    if k == "getLocalTime":
        return "clock"
    if k == "_ZN14HardwareSerial9availableEv":
        return "available"
    if k == "_ZN14HardwareSerial4readEv":
        return "read"
    if k in (
        "abort",
        "esp_deep_sleep",
        "esp_deep_sleep_start",
        "_ZN8EspClass7restartEv",
        "esp_restart",
        "exit",
    ):
        return "stop"
    if k in ("_ZN10ZigbeeCore5beginE13zigbee_role_tb",):
        return "zigbee"
    if k == "_ZN10ZigbeeCore11addEndpointEP8ZigbeeEP":
        return "endpoint"
    if k == "_ZNSt8__detail15_List_node_base7_M_hookEPS0_":
        return "hook"
    if k == "xQueueGenericCreate":
        return "queue"
    if k == "_ZN10OpenThread15otGetDeviceRoleEv":
        return "role"
    if "MicroInterpreter5input" in k or "MicroInterpreter6output" in k:
        return "tensor"
    if k == "esp_camera_sensor_get":
        return "camera"
    if k.startswith("_ZN6StringC") or "toStringEv" in k or "errorToString" in k:
        return "string"
    if "NetworkClientC" in k or "NetworkClientSecureC" in k:
        return "client"
    if k in ("_Znwj", "_Znaj", "malloc", "calloc"):
        return "heap"
    if k in ("millis", "micros"):
        return "time"
    if k == "_ZN9WiFiMulti3runEjb":
        return "multi"
    if "3GETEv" in k:
        return "get"
    if "WiFi" in k and ("statusEv" in k or "waitForConnectResult" in k):
        return "wifi"
    if "available" in k or "Available" in k or "cvbEv" in k or "9connectedEv" in k:
        return "zero"
    if k in ("_ZN14HardwareSerial5writeEPKhj", "uart_send_msg_with_break"):
        return "uart"
    if k in ("rmtWrite", "rmtWriteAsync", "rmtWriteLooping"):
        return "pulse"
    if k in (
        "__cxa_guard_acquire",
        "_ZNK16NetworkInterface7startedEv",
        "_ZN13ArduinoMatter20isDeviceCommissionedEv",
        "rmtTransmitCompleted",
        "_Z13otExecCommandPKcS0_P15ot_cmd_return_t",
        "xTaskCreatePinnedToCore",
        "_ZN12ESP_NOW_Peer3addEv",
        "_ZN12ESP_NOW_Peer4sendEPKhi",
        "rmtInit",
        "digitalRead",
    ):
        return "yes"
    if any(
        t in k
        for t in (
            "begin",
            "connect",
            "attach",
            "init",
            "read",
            "Read",
            "isConnected",
            "enabled",
            "write",
            "send",
            "mount",
            "print",
            "isReady",
        )
    ):
        return "ready"
    return "zero"


def fixture(i, d, m):
    ass = ['.section .text.stubs,"ax"']
    services = []
    for k, s in m["services"].items():
        if k in ("strlen", "memset", "memmove", "memcpy"):
            continue
        ass.append(f".global {k}\n{k}:\n li t0,{s['id']}\n j enter_service")
        fields = ",".join(str(v) for v in s["slots"]) or "0"
        services.append(
            f"[{s['id']}]={{1,{len(s['slots'])},dev_{behavior(s['name'], 'time' in m['services'])},{s['output']},{{{fields}}}}},"
        )
    for k, n in m["objects"].items():
        ass.append(f'.global {k}\n.section .external,"aw",@nobits\n.balign 16\n{k}:')
        if k.startswith("_ZTV"):
            ass[-1] = f'.global {k}\n.section .rodata,"a"\n.balign 4\n{k}:'
            ass.append(f".rept {max(32,(n+3)//4)}\n .word empty_callback\n.endr")
        elif k == "g_model":
            path = (SDK / manifest()[i - 1]["path"]).with_name("model.cpp")
            values = re.findall(
                r"0x[0-9a-fA-F]{2}",
                path.read_text().split("g_model[] = {")[1].split("}")[0],
            )
            ass[-1] = f'.global {k}\n.section .rodata,"a"\n.balign 16\n{k}:'
            ass.append(".byte " + ",".join(values))
        elif k == "kInferencesPerCycle":
            ass[-1] = f'.global {k}\n.section .rodata,"a"\n.balign 4\n{k}: .word 20'
        else:
            ass.append(f".space {max(n,1024)}")
    (d / "devices.S").write_text("\n".join(ass) + "\n")
    obs = ",".join(
        "{%d,%d}" % (m["symbols"].index(k), n) for k, n in m["observed"].items() if n
    )
    features = ""
    if "_ZN12WiFiSTAClass10macAddressEPh" in m["services"]:
        features += "#define STATION_MAC 1\n"
    if "time" in m["services"]:
        features += "#define WALLCLOCK 1\n"
    if "_Z17onReceiveFunctionv" in m["symbols"]:
        features += "#define LOOPBACK 1\n"
    if "Serial1" in m["objects"]:
        features += "#define SERIAL_ONE " + str(m["symbols"].index("Serial1")) + "\n"
    (d / "devices.h").write_text(
        features
        + f'#define COUNT {len(m["symbols"])}\nstatic const struct Decl ports[COUNT]={{\n'
        + "\n".join(services)
        + "\n};\nstatic const struct View views[] = {"
        + obs
        + "};\n"
    )
