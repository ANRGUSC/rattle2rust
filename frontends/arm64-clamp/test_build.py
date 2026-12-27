"""Exercise the linked symbol, including nonzero upper halves of arguments."""
import itertools
import sys
import tempfile
from pathlib import Path

from elftools.elf.elffile import ELFFile
from unicorn import Uc, UC_ARCH_ARM64, UC_MODE_ARM
from unicorn.arm64_const import UC_ARM64_REG_X0, UC_ARM64_REG_X1, UC_ARM64_REG_LR, UC_ARM64_REG_PC

from build import build, prepare


def check_leaf(path):
    with path.open("rb") as stream:
        elf = ELFFile(stream)
        symbol, = elf.get_section_by_name(".symtab").get_symbol_by_name("clamp")
        text = elf.get_section_by_name(".text")
        entry = elf["e_entry"]
        if not (elf["e_machine"] == "EM_AARCH64" and
                entry == symbol["st_value"] == text["sh_addr"] == 0x10000 and
                symbol["st_size"] == text.data_size == 12):
            raise ValueError("unexpected clamp layout")
        cpu = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        cpu.mem_map(entry, 4096)
        cpu.mem_write(entry, text.data())
    values = [0, 1, 2, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff]
    stop = entry + 128
    count = 0
    for x, limit, a, b in itertools.product(values, values, [0, 0xffffffff], [0, 0xaaaaaaaa]):
        cpu.reg_write(UC_ARM64_REG_X0, a << 32 | x)
        cpu.reg_write(UC_ARM64_REG_X1, b << 32 | limit)
        cpu.reg_write(UC_ARM64_REG_LR, stop)
        cpu.emu_start(entry, stop, count=4)
        result = cpu.reg_read(UC_ARM64_REG_X0) & 0xffffffff
        if cpu.reg_read(UC_ARM64_REG_PC) != stop or result != min(x, limit):
            raise AssertionError((x, limit, a, b, result))
        count += 1
    print(count, "ARM64 cases passed")


if __name__ == "__main__":
    header = Path(sys.argv[1])
    with tempfile.TemporaryDirectory() as work:
        bad = Path(work) / "bad.lean"
        bad.write_bytes(header.read_bytes() + b" ")
        try:
            prepare(bad)
        except ValueError as error:
            if str(error) != "header digest mismatch":
                raise
        else:
            raise AssertionError("accepted altered header")
        out = Path(work) / "out"
        build(header, out)
        check_leaf(out / "clamp.elf")
