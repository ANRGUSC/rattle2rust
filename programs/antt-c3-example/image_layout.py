"""ELF placements shared by the independent trace and Lean checks.

The certificate covers a fixed instruction shape with AUIPC-zero / JALR
calls. Layouts are read from the linked file, never from the linker script.
"""
from dataclasses import dataclass
import struct


@dataclass(frozen=True)
class Layout:
    entry: int
    main: int
    weight: int
    advance: int
    samples: int

    @property
    def wait(self):
        return self.main + 352

    def lean(self):
        # Only data are generated. The instruction decoder and theorems
        # remain identical across builds.
        return "".join(f"def {k} : Nat := {v:#x}\n" for k, v in [
            ("linkedOrigin", self.entry), ("mainStart", self.main),
            ("weightEntry", self.weight), ("advanceEntry", self.advance),
            ("bufferAddress", self.samples),
        ])

    def document(self):
        return {k: hex(v) for k, v in vars(self).items()}


# Kept for replaying raw instruction traces recorded before layout support.
ORIGINAL = Layout(0x40380000, 0x40380012, 0x4038017c, 0x40380178, 0x40380184)


def linked_layout(data, readings, window):
    # window() checks the ELF header and exactly one identity-mapped segment.
    main, _, body = window(data, "firmware_main")
    weight, _, left = window(data, "r2r_weighted")
    advance, _, right = window(data, "r2r_advance")
    if (len(body), len(left), len(right), len(readings)) != (358, 8, 4, 12):
        raise ValueError("unexpected linked code or reading count")
    entry, ph = struct.unpack_from("<II", data, 24)
    pn = struct.unpack_from("<H", data, 44)[0]
    seg, = [s for i in range(pn) if (s := struct.unpack_from("<8I", data, ph + i*32))[0] == 1]
    if entry != seg[2] or entry % 4 or entry < 0x40380000 or entry + seg[5] > 0x403c0000:
        raise ValueError("expected aligned entry and segment within C3 IRAM")
    image = data[seg[1]:seg[1]+seg[4]]
    # A unique match selects the candidate buffer independently of the
    # machine instructions. Lean checks that setup computes this address.
    raw = b"".join(struct.pack("<III", *r) for r in readings)
    i = image.find(raw)
    if i < 0 or i % 4 or image.find(raw, i+1) != -1:
        raise ValueError("expected one aligned linked sample buffer")
    samples = entry + i
    if not (entry + 12 <= main and main + 358 <= min(weight, advance)
            and (weight + 8 <= advance or advance + 4 <= weight)
            and max(weight + 8, advance + 4) <= samples):
        raise ValueError("overlap or invalid order in linked regions")
    if max(main - entry - 4, weight - main - 102, advance - main - 114,
           samples % 4096) >= 2048:
        raise ValueError("unsupported relocation outside positive 12-bit range")
    return Layout(entry, main, weight, advance, samples), image
