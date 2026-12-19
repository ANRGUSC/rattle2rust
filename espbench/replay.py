"""Compare original C++ device interactions with each RV32 Rattle port."""

import json, struct, sys, subprocess, shutil, hashlib
from fetch import ROOT, dev, fetch
from r2r.program import compile_lowered, lower
from r2r.front import demand
from r2r.build import command


def prepare(name):
    rows = [r for r in dev if r["path"].endswith("/" + name + ".ino")]
    demand(len(rows) == 1, "requires a unique development source")
    source = fetch(rows[0])
    dest = ROOT.parent / "build/espbench" / name
    dest.mkdir(exist_ok=True, parents=True)
    (dest / "rom").mkdir(exist_ok=True)
    (dest / "driver").mkdir(exist_ok=True)
    for header in (
        "NetworkClientSecure.h",
        "MacAddress.h",
        "ESP32_NOW.h",
        "ESP32_NOW_Serial.h",
        "esp_wifi.h",
        "WiFiAP.h",
        "NetworkClient.h",
        "BLEAdvertising.h",
        "BLEBeacon.h",
        "BLEEddystoneURL.h",
        "BLEEddystoneTLM.h",
        "esp_sleep.h",
        "ES8388.h",
        "FS.h",
        "SD_MMC.h",
        "DNSServer.h",
        "WebServer.h",
        "ESPmDNS.h",
        "esp_wps.h",
        "driver/twai.h",
        "esp_mac.h",
        "SimpleBLE.h",
        "esp_task_wdt.h",
        "BLEDevice.h",
        "BLEScan.h",
        "BLEAdvertisedDevice.h",
        "BLEUtils.h",
        "BLEServer.h",
        "BLE2902.h",
        "BLE2901.h",
        "HTTPClient.h",
        "NetworkUdp.h",
        "ETH.h",
        "SPI.h",
        "esp_system.h",
        "rom/ets_sys.h",
        "Arduino.h",
        "ESP_I2S.h",
        "Wire.h",
        "Ticker.h",
        "Preferences.h",
        "EEPROM.h",
        "WiFi.h",
        "NetBIOS.h",
        "sdkconfig.h",
        "WiFiMulti.h",
        "AsyncUDP.h",
    ):
        (dest / header).write_text("")
    case = name.replace("-", "_")
    (dest / "original.cpp").write_text(
        f'#define CASE_{case} 1\n#include "device.hpp"\n#include "ble.hpp"\n#include "twai.hpp"\n#include "ethernet.hpp"\n#include "http.hpp"\n#include "system.hpp"\n#include "clients.hpp"\n#include "now.hpp"\n#include "server.hpp"\n#include "ipv6.hpp"\n#include "beacons.hpp"\n#include "periodic.hpp"\n#include "audio.hpp"\n#include "access.hpp"\n#include "storage.hpp"\n#include "local.hpp"\n#include "session.hpp"\n#include "stream.hpp"\n#include "{source}"\n#include "schedule.hpp"\n'
    )
    return record(dest, name, rows[0]["blob"])


def record(dest, name, blob):
    command(
        [
            "g++",
            "-std=gnu++17",
            *(["-funsigned-char"] if name == "EddystoneURL_Beacon" else []),
            *(["-fpermissive"] if name == "Semaphore" else []),
            "-O1",
            "-I",
            ROOT,
            "-I",
            dest,
            "original.cpp",
            "-o",
            "original",
        ],
        cwd=dest,
    )
    data = subprocess.check_output([dest / "original"], timeout=5, cwd=dest)
    events = sum(op == 0 for op, *_ in struct.iter_unpack("<IIII", data))
    demand(0 < events < len(data) // 16, "empty replay")
    (dest / "events.bin").write_bytes(data)
    shutil.copy(ROOT / "replay.rs", dest / "replay.rs")
    return dest, dict(
        sketch=name,
        blob=blob,
        events=events,
        operations=len(data) // 16 - events,
        trace=hashlib.sha256(data).hexdigest(),
    )


def run(name):
    folder, report = prepare(name)
    src = (ROOT / "ports" / (name + ".rt")).read_text()
    return compare(folder, report, src)


def compare(folder, report, src):
    report["port"] = hashlib.sha256(src.encode()).hexdigest()
    lowered = lower(src, folder)
    for arch in ("rv32im", "rv32imc"):
        lib = compile_lowered(lowered, folder, arch)
        args = [
            "rustc",
            "+1.90.0",
            "--edition=2021",
            "--target=riscv" + arch[2:] + "-unknown-none-elf",
            "-Copt-level=2",
            "-Cpanic=abort",
            "--extern",
            "program=" + str(lib),
            "replay.rs",
            "-o",
            arch,
        ]
        command(args, cwd=folder)
        subprocess.run(["qemu-riscv32", folder / arch], check=True, timeout=10)
        report[arch] = "pass"
    print(report, flush=True)
    return report


if __name__ == "__main__":
    names = sys.argv[1:] or sorted(p.stem for p in (ROOT / "ports").glob("*.rt"))
    reports = [run(name) for name in names]
    if not sys.argv[1:]:
        (ROOT / "results.json").write_text(json.dumps(reports, indent=2) + "\n")
