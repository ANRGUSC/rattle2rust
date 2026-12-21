"""Extract optimizer callees from executable ELF symbols for the Lean interpreter."""
from shape_replay import digest

CALLEES = {
    "is_parted": (0x403811de, 282, "eb243b5b1de588b4bff1629c59215252a85c33b7c0828d4d4e803c9a6c549832"),
    "lower_row": (0x40381f1e, 10, "fb9880b3f242e3addb742954a3c0b18cc559fd7ce195be050b970c7f083fcf3a"),
    "is_pair": (0x40380d7e, 1120, "9b847bd5efbf822d1e99f3a350479e99e7d5d469271c6ba45131b987c7c7c5f3"),
    "words_below": (0x403800c4, 292, "f17e18a8af55023d39ec3c32b7f5654d03e257033e36693fe90617c018cc44c3"),
    "was_loaded_alone": (0x40381494, 908, "eb7873ad25bfe089271371c10dfc1c7026894da40a2d0c3b92df8f22601536bd"),
}


def extract_calls(data, symbols):
    result = {}
    # Pack little-endian bytes as a numeral so Lean can fetch high offsets
    # without walking a long list for every instruction.
    lines = ["namespace ShapeEdges", "def callFetch (pc : Nat) : Option Nat :="]
    for name, (addr, size, expected) in CALLEES.items():
        pc, n, start = symbols[name]
        raw = data[start:start+n]
        if (pc, n, digest(raw)) != (addr, size, expected):
            raise ValueError(f"unexpected linked body for {name}")
        result[name] = dict(pc=hex(pc), bytes=n, sha256=expected)
        lines.append(f"  if {pc:#x} ≤ pc ∧ pc < {pc+n:#x} then")
        lines.append(f"    some ((0x{raw[::-1].hex()} >>> ((pc - {pc:#x}) * 8)) &&& 0xffffffff)")
        lines.append("  else")
    return "\n".join(lines + ["    none", "end ShapeEdges", ""]), result
