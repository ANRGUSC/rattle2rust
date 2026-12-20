"""Static RV32IM -> compatible Rattle. The compiled code never fetches a guest opcode."""

NAMES = "add sub sll sltu slt xor srl sra or and mul div divu rem remu invalid auipc jal jalr beq bne blt bge bltu bgeu lb lh lw lbu lhu sb sh sw fence".split()
IMMS = {0, 2, 3, 4, 5, 6, 7, 8, 9}
FORMS = [(op, False) for op in range(34) if op != 15] + [
    (op, True) for op in sorted(IMMS)
]
CHUNK = 192
START = 65536


def name(op, imm):
    if (op, imm) not in FORMS:
        raise ValueError((op, imm))
    return NAMES[op] + ("i" if imm else "")


def operation(op, imm):
    """Each function implements a single operation, with explicit register numbers."""
    out = [f"fn {name(op, imm)}(s: &mut [u32], d: u32, a: u32, b: u32, k: u32) {{"]

    def line(x):
        out.append("    " + x)

    line("let pc = s[32];")
    if op < 15 or 18 <= op <= 32:
        line("let x = s[a as usize];")
    if op < 15 or 19 <= op <= 24 or 30 <= op <= 32:
        line("let y = k;" if imm else "let y = s[b as usize];")
    nxt = "pc.wrapping_add(4)"
    dst = None
    if op in (4, 21, 22):
        line("let left = x.wrapping_add(2147483648);")
        line("let right = y.wrapping_add(2147483648);")
    if op < 11:
        if op == 7:
            line("let sh = y & 31;")
            line(
                "let fill = if x < 2147483648 { 0u32 } else { 4294967295 - (4294967295u32 >> sh) };"
            )
        dst = [
            "x.wrapping_add(y)",
            "x.wrapping_sub(y)",
            "x << (y & 31)",
            "if x < y { 1u32 } else { 0u32 }",
            "if left < right { 1u32 } else { 0u32 }",
            "(x | y) - (x & y)",
            "x >> (y & 31)",
            "(x >> sh) | fill",
            "x | y",
            "x & y",
            "x.wrapping_mul(y)",
        ][op]
    elif op < 15:
        div = op <= 12
        signed = op in (11, 13)
        line("let mut v = " + ("4294967295u32;" if div else "x;"))
        line("if y != 0 {")
        symbol = "/" if div else "%"
        if signed:
            line("    let u = if x < 2147483648 { x } else { 0u32.wrapping_sub(x) };")
            line("    let w = if y < 2147483648 { y } else { 0u32.wrapping_sub(y) };")
            line(f"    v = u {symbol} w;")
            cond = "(x < 2147483648) != (y < 2147483648)" if div else "x >= 2147483648"
            line(f"    if {cond} {{ v = 0u32.wrapping_sub(v); }}")
        else:
            line(f"    v = x {symbol} y;")
        line("}")
        dst = "v"
    elif op == 16:
        dst = "pc.wrapping_add(k)"
    elif op in (17, 18):
        dst = nxt
        nxt = "pc.wrapping_add(k)" if op == 17 else "x.wrapping_add(k) & 4294967294"
    elif 19 <= op <= 24:
        cond = ["x == y", "x != y", "left < right", "left >= right", "x < y", "x >= y"][
            op - 19
        ]
        nxt = f"if {cond} {{ pc.wrapping_add(k) }} else {{ {nxt} }}"
    elif 25 <= op <= 32:
        width = [1, 2, 4, 1, 2, 1, 2, 4][op - 25]
        mask = (1 << (8 * width)) - 1
        lo = 65536 if op < 30 else 131072
        line("let addr = x.wrapping_add(k);")
        aligned = "" if width == 1 else f" || (addr & {width-1}) != 0"
        line(f"if addr < {lo} || addr >= 524288{aligned} {{ s[32] = 0; return; }}")
        line("let j = (addr >> 2) as usize + 33;")
        if width < 4:
            line("let sh = (addr & 3) * 8;")
        if op < 30:
            if width == 4:
                dst = "s[j]"
            else:
                line(f"let bits = (s[j] >> sh) & {mask};")
                dst = (
                    "bits"
                    if op >= 28
                    else f"if bits > {mask//2} {{ bits | {4294967295-mask} }} else {{ bits }}"
                )
        elif width == 4:
            line("s[j] = y;")
        else:
            line(
                f"s[j] = (s[j] & (4294967295 - ({mask}u32 << sh))) | ((y & {mask}) << sh);"
            )
    if dst is not None:
        line(f"if d != 0 {{ s[d as usize] = {dst}; }}")
    line(f"s[32] = {nxt};")
    return "\n".join(out + ["}", ""])


def leaf(row):
    _, e, k = row
    op, imm = (e >> 15) & 63, bool(e >> 21)
    if not 0 <= e < 1 << 22 or not 0 <= k < 1 << 32:
        raise ValueError("invalid encoding")
    d, a, b = e & 31, (e >> 5) & 31, (e >> 10) & 31
    if d and (19 <= op <= 24 or op >= 30):
        raise ValueError("nonzero destination")
    return f"{name(op,imm)}(s,{d},{a},{b},{k});"


def tree(xs, base, stride):
    if len(xs) == 1:
        return xs[0]
    mid = len(xs) // 2
    pc = base + stride * mid
    return (
        f"if p<{pc}{{{tree(xs[:mid],base,stride)}}}else{{{tree(xs[mid:],pc,stride)}}}"
    )


def generate(rows):
    if not 1 <= len(rows) <= 16384:
        raise ValueError("invalid size")
    chunks, calls = [], []
    for j, lo in enumerate(range(0, len(rows), CHUNK)):
        body = tree(list(map(leaf, rows[lo : lo + CHUNK])), START + 4 * lo, 4)
        chunks.append(f"fn part{j}(s: &mut [u32],p:u32){{{body}}}\n")
        calls.append(f"part{j}(s,p);")
    entry = (
        "pub fn program(s: &mut [u32], event: u32, arg: u32, io: fn(u32,u32,u32) -> u32) {\n"
        "let p = s[32];\n"
        f"if p < 65536 || p >= {START+4*len(rows)} || (p & 3) != 0 {{ s[32] = 0; return; }}\n"
        + tree(calls, START, 4 * CHUNK)
        + "\n}\n"
    )
    return entry, chunks


if __name__ == "__main__":
    print("".join(operation(*form) for form in FORMS), end="")
