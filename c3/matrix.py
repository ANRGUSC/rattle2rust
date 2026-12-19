"""Record evidence separately for each ESP32-C3 image, including failures."""

import hashlib
import json
import sys
from bench import emulate, validate
from build import ROOT, DEV, HELD

IMAGES = ("timer", *DEV, *HELD, "loopback")
SECONDS = {"StartCounter": 5, "WireScan": 5, "ledcWrite_RGB": 10}


def record(folder, name, log, manifest):
    if (
        manifest["program"]
        != ("FunctionalInterruptStruct" if name in ("timer", "loopback") else name)
        or manifest["timer"] != (name == "timer")
        or manifest["loopback"] != (name == "loopback")
    ):
        raise ValueError("image mode mismatch")
    for suffix, key in [(".merged.bin", "flash_sha256"), (".bin", "sha256")]:
        if (
            hashlib.sha256(
                (folder / ("images/firmware.ino" + suffix)).read_bytes()
            ).hexdigest()
            != manifest[key]
        ):
            raise ValueError("stale firmware")
    manifest = dict(
        manifest,
        rust_sha256=hashlib.sha256((folder / "program.rs").read_bytes()).hexdigest(),
        library_sha256=hashlib.sha256(
            (folder / "libprogram_rv32imc.a").read_bytes()
        ).hexdigest(),
    )
    if name == "loopback":
        return dict(manifest, status="board required")
    result = dict(manifest, seconds=SECONDS.get(name, 3))
    try:
        result["last"] = validate(log, manifest["program"], manifest["timer"])
    except ValueError as error:
        result["status"] = "failed"
        result["error"] = str(error)
        result["diagnostic"] = next(
            (
                s.strip()
                for s in log.splitlines()
                if any(
                    x in s
                    for x in (
                        "Guru Meditation",
                        "argument is invalid",
                        "abort()",
                        "device error",
                    )
                )
            ),
            "",
        )
        return result
    result["status"] = "liveness only"
    if name == "timer":
        result["status"] = "event transcript"
    elif name == "StartCounter":
        result["status"] = "persistent restarts"
    elif name in ("LEDCSingleChannel", "LEDCSoftwareFade", "SigmaDelta"):
        result["status"] = "sampled phase"
    elif name == "WireScan":
        result["scan_errors"] = log.count("I2C error")
    elif name == "RepeatTimer":
        result["alarms"] = log.count("Alarm ")
    elif name == "ledcWrite_RGB":
        phases = [
            line for line in log.splitlines() if line.startswith("R2R message 627 ")
        ]
        if len(phases) < 6 or any(
            s != f"R2R message 627 {i%3}" for i, s in enumerate(phases)
        ):
            result.update(status="failed", error="RGB phase order")
        else:
            result["status"] = "RGB phase order"
    return result


if __name__ == "__main__":
    base = ROOT / "build/c3"
    results = {}
    for name in IMAGES:
        folder = base / name
        if name == "loopback":
            log, m = "", json.loads((folder / "image.json").read_text())
        else:
            log, m = emulate(folder, SECONDS.get(name, 3))
            (folder / "serial.log").write_text(log)
        results[name] = record(folder, name, log, m)
        print(name, results[name]["status"], flush=True)
        (base / "matrix.json").write_text(json.dumps(results, indent=2) + "\n")
    sys.exit(int(any(x["status"] == "failed" for x in results.values())))
