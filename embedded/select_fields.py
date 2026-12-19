"""Freeze one hundred distinct documented field layouts without invoking r2r."""

import hashlib, io, re, sys, tarfile
from pathlib import Path

SHA = "df1bbcfa3ab2979171263db80804dabc38bdd45450c7eb775ee3f81d552cf0ba"
DEVICES = "uart0 i2c0 apb_saradc ledc timg0 systimer gpio spi2 rmt dma i2s0 twai0 usb_device io_mux rtc_cntl uhci0 system gpio_sd".split()
ROOT = Path(__file__).resolve().parent


def select(archive):
    data = Path(archive).read_bytes()
    if hashlib.sha256(data).hexdigest() != SHA:
        raise ValueError("expected esp32c3 0.28.0")
    groups = {d: [] for d in DEVICES}
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        for entry in tar:
            path = entry.name.split("/src/")[-1]
            d = path.split("/")[0]
            if d not in groups or not path.endswith(".rs"):
                continue
            src = tar.extractfile(entry).read().decode()
            for m in re.finditer(
                r'#\[doc = "Bits? (\d+)(?::(\d+))? - [^\n]*\n\s*#\[inline\(always\)\]\s*pub fn (\w+)\(&self\) -> \w+_R \{',
                src,
            ):
                lo, hi = int(m[1]), int(m[2] or m[1])
                if 0 <= lo <= hi < 32:
                    groups[d].append((path, m[3], lo, hi))
    for group in groups.values():
        group.sort(reverse=True)
    seen = set()
    while any(groups.values()):
        for group in groups.values():
            while group:
                path, name, lo, hi = group.pop()
                if (lo, hi) not in seen:
                    yield path, name, lo, hi
                    seen.add((lo, hi))
                    if len(seen) == 100:
                        return
                    break
    raise ValueError("insufficient distinct layouts")


def manifest(archive):
    return "module\treader\tlo\thi\n" + "".join(
        "%s\t%s\t%d\t%d\n" % r for r in select(archive)
    )


if __name__ == "__main__":
    sys.stdout.write(manifest(sys.argv[1]))
