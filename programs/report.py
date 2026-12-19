"""Summarize every native compile, separating partition limits and empty builds."""

import json
from pathlib import Path
from graph import HERE
from native import target


def summarize():
    out = HERE.parent / "build/expanded"
    records = []
    for i, row in enumerate(json.loads((HERE / "frozen.json").read_text())["programs"]):
        folder = out / row["split"]
        src = folder / f"{i:03}.json"
        r = json.loads(src.read_text())
        if r["path"] != row["path"]:
            raise ValueError(src)
        log = src.with_suffix(".log").read_text()
        r["split"] = row["split"]
        if r["linked"]:
            # The Arduino-ESP32 C3 build uses ARDUINO_USB_MODE=1. Four OTG
            # sketches explicitly select empty setup and loop in that configuration.
            r["status"] = "empty" if i in (8, 12, 39, 58, 70) else "default"
        elif "Sketch too big" in log:
            retry = folder / "large" / src.name
            large = json.loads(retry.read_text())
            if large.pop("path") != row["path"]:
                raise ValueError(retry)
            r["large"] = large
            r["status"] = "large" if large["linked"] else "large failed"
        else:
            r["status"] = "timeout" if r.get("timeout") else "build failed"
            r["diagnostic"] = next(
                (
                    s.split("error:")[-1].strip()
                    for s in log.splitlines()
                    if "error:" in s
                ),
                r["status"],
            )
        records.append(r)
    if len(records) != 100:
        raise ValueError("count")
    return dict(
        target=target,
        retry=target + ",PartitionScheme=huge_app",
        core="3.2.1",
        cases=records,
    )


if __name__ == "__main__":
    print(json.dumps(summarize(), indent=2))
