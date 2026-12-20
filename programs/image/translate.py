"""Lower GNU disassembly into Rattle actions. Fail closed on gaps or unknowns."""

import re, struct
from collect import *
from elftools.elf.elffile import ELFFile

ALU = "add sub sll sltu slt xor srl sra or and mul div divu rem remu".split()
BR = "beq bne blt bge bltu bgeu".split()
MEM = "lb lh lw lbu lhu sb sh sw".split()


def reg(s):
    if not re.fullmatch("x([0-9]|[12][0-9]|3[01])", s):
        raise ValueError(s)
    return int(s[1:])


def action(pc, ins, args):
    a = b = d = k = 0
    imm = False
    if ins == "fence.tso":
        op = 33
    elif ins in BR:
        op = 19 + BR.index(ins)
        a, b = map(reg, args[:2])
        k = int(args[2], 16) - pc
    elif ins in MEM + ["jalr"]:
        op = 18 if ins == "jalr" else 25 + MEM.index(ins)
        if op >= 30:
            b = reg(args[0])
        else:
            d = reg(args[0])
        a = reg(args[2])
        k = int(args[1], 0)
    elif ins == "jal":
        op = 17
        d = reg(args[0])
        k = int(args[1], 16) - pc
    elif ins in ("lui", "auipc"):
        op = 0 if ins == "lui" else 16
        imm = op == 0
        d = reg(args[0])
        k = int(args[1], 0) << 12
    else:
        imm = ins.endswith("i") or ins == "sltiu"
        op = ALU.index("sltu" if ins == "sltiu" else ins.removesuffix("i"))
        d, a = map(reg, args[:2])
        if imm:
            k = int(args[2], 0)
        else:
            b = reg(args[2])
    return [d + (a << 5) + (b << 10) + (op << 15) + (imm << 21), k & 0xFFFFFFFF]


def translate(path):
    with path.open("rb") as f:
        elf = ELFFile(f)
        tab = elf.get_section_by_name(".symtab")

        def sym(n):
            return tab.get_symbol_by_name(n)[0]["st_value"]

        start, end, stop = map(sym, ("sketch_start", "sketch_end", "stop"))
        buf = bytearray(524288)
        for seg in elf.iter_segments():
            if seg["p_type"] == "PT_LOAD":
                a = seg["p_vaddr"]
                buf[a : a + seg["p_filesz"]] = seg.data()
        if (
            elf["e_entry"] != 65536
            or stop != 65536 + elf.get_section_by_name(".text").data_size
        ):
            raise ValueError(path)
        for sec in elf.iter_sections():
            if (
                sec["sh_flags"] & 4
                and sec.data_size
                and sec.name not in (".text", ".finish")
            ):
                raise ValueError(sec.name)
    lines = subprocess.check_output(
        [P + "objdump", "-d", "-M", "numeric,no-aliases", "-j", ".text", path],
        text=True,
    )
    pairs = []
    for line in lines.splitlines():
        m = re.match(r"\s*([\da-f]+):\s+([\da-f]{8})\s+(\S+)\s*(.*)", line)
        if not m:
            continue
        addr, hexcode, ins, args = m.groups()
        pc = int(addr, 16)
        if (
            pc != 65536 + 4 * len(pairs)
            or int(hexcode, 16) != struct.unpack_from("<I", buf, pc)[0]
        ):
            raise ValueError(line)
        args = re.split("[,()]", args.split("#")[0].split("<")[0].strip())
        pairs.append([int(hexcode, 16), *action(pc, ins, args)])
    if 65536 + 4 * len(pairs) != stop:
        raise ValueError("gap")
    return pairs, buf, start, end, stop


if __name__ == "__main__":
    for i in select(sys.argv[1]):
        for m in (0, 1):
            p = OUT / f"{i:03}" / f"ref{m}"
            print(i, m, len(translate(p)[0]))
