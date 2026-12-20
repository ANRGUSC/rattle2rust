"""A wrong step must admit a counterexample, including rarely executed operations."""

from symbolic import HERE, obligation, lift, z


def test():
    source = (HERE / "Step.rt").read_text()
    for label, op, imm, old, new in [
        ("PC stride", 0, True, "pc.wrapping_add(4)", "pc.wrapping_add(8)"),
        (
            "branch reversal",
            21,
            False,
            "op == 21 && signed_a <",
            "op == 21 && signed_a >",
        ),
        ("misaligned jalr", 18, False, "& 4294967294", "& 4294967295"),
        ("zero register", 2, True, "if d != 0", "if d == 0"),
        ("byte lane", 30, False, "(addr & 3) * 8", "(addr & 3) * 4"),
        ("sign extension", 25, False, "op <= 26 &&", "op == 26 &&"),
        ("division by zero", 11, False, "v = 4294967295;", "v = 0;"),
        ("opcode field", 1, False, "event >> 15", "event >> 16"),
        ("unsafe shift", 6, False, "b & 31", "b & 63"),
        ("read-only memory", 32, False, "addr < 131072", "addr < 65536"),
    ]:
        if source.count(old) != 1:
            raise ValueError(label)
        mutant = lift(source.replace(old, new).encode())["body"]
        solver = obligation(mutant, op, imm)
        if solver.check() != z.sat:
            raise ValueError(label)
        print("rejected", label)


if __name__ == "__main__":
    test()
