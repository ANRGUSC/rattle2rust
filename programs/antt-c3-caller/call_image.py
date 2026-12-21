"""Extract optimizer callees from executable ELF symbols for the Lean interpreter."""
from shape_replay import digest

CALLEES = {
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
