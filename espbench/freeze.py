"""Metadata-only selection. Never reads sketch bodies."""

import hashlib, json, urllib.request, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REV = "ac961f671abd5ae1da0a15fd4bee71ed807c2cf3"
URL = (
    "https://api.github.com/repos/espressif/arduino-esp32/git/trees/"
    + REV
    + "?recursive=1"
)


def choose(tree):
    assert tree["sha"] == REV and not tree["truncated"]
    rows = []
    for item in tree["tree"]:
        p = item["path"]
        if (
            not p.startswith("libraries/")
            or "/examples/" not in p
            or not p.endswith(".ino")
        ):
            continue
        lib = p.split("/")[1]
        family = p.split("/")[3] if lib == "ESP32" else lib
        if family in (
            "CI",
            "Template",
            "Utilities",
            "Camera",
            "BluetoothSerial",
            "Touch",
            "DeepSleep",
            "HWCDC_Events",
            "USB",
            "SD_MMC",
            "RMT",
            "Zigbee",
            "Matter",
            "OpenThread",
            "RainMaker",
            "TFLiteMicro",
            "ESP_SR",
            "Update",
            "ArduinoOTA",
            "HTTPUpdate",
            "HTTPUpdateServer",
            "NetworkClientSecure",
            "Insights",
            "WiFiProv",
            "PPP",
        ):
            continue
        if family.startswith("AnalogRead"):
            family = "AnalogRead"
        if family in ("SPIFFS", "FFat", "LittleFS", "SD"):
            family = "filesystems"
        if family in ("SimpleBLE", "BLE"):
            family = "BLE"
        if any(
            s in p.lower()
            for s in (
                "auth",
                "diagnostic",
                "secure",
                "password",
                "legacy",
                "webupdater",
            )
        ):
            continue
        rows.append(dict(path=p, bytes=item["size"], family=family, blob=item["sha"]))
    rows = sorted(rows, key=lambda r: (r["bytes"], r["path"]))[:100]
    assert len(rows) == 100

    def rank(f):
        return hashlib.sha256(("r2r-esp-v1/" + f).encode()).digest()

    # First exact subset in seeded family order.
    choices = {0: []}
    for family in sorted({r["family"] for r in rows}, key=rank):
        n = sum(r["family"] == family for r in rows)
        for total, prior in list(choices.items()):
            choices.setdefault(total + n, prior + [family])
    for r in rows:
        r["split"] = "held" if r["family"] in choices[20] else "dev"
    return dict(repo="espressif/arduino-esp32", revision=REV, programs=rows)


if __name__ == "__main__":
    tree = (
        json.load(open(sys.argv[1]))
        if len(sys.argv) > 1
        else json.load(urllib.request.urlopen(URL))
    )
    manifest = choose(tree)
    print(json.dumps(manifest, indent=2))
