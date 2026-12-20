#!/usr/bin/env python3
"""Bind the Lean window to an ELF, then check the named ESP32-C3 UART observations."""
import hashlib
import json
from pathlib import Path
import re
import selectors
import struct
import subprocess
import sys
import time

def unique(items, role):
    if len(items) != 1:
        raise ValueError(f"expected one {role}, got {len(items)}")
    return items[0]

def window(path):
    data = path.read_bytes()
    if data[:7] != b"\x7fELF\x01\x01\x01":
        raise ValueError("expected little-endian ELF32")
    header = struct.unpack_from("<HHIIIIIHHHHHH", data, 16)
    kind, arch, _, entry, phoff, shoff, _, _, phsize, phnum, shsize, shnum, _ = header
    if kind != 2 or arch != 243 or phsize != 32 or shsize != 40:
        raise ValueError("wrong ELF executable format")
    ph = [struct.unpack_from("<8I", data, phoff + i*phsize) for i in range(phnum)]
    sh = [struct.unpack_from("<10I", data, shoff + i*shsize) for i in range(shnum)]
    symtab = unique([s for s in sh if s[1] == 2], "static symbol table")
    names = sh[symtab[6]]
    def symbol(name):
        matches = []
        for i in range(symtab[4], symtab[4] + symtab[5], 16):
            off, start, size, info, _, section = struct.unpack_from("<IIIBBH", data, i)
            text = data[names[4]+off:data.index(0, names[4]+off, names[4]+names[5])]
            if text == name.encode() and info & 15 == 2 and 0 < section < len(sh):
                matches.append((start,size))
        return unique(matches, name)
    start, n = symbol("guarded_pair_row")
    second, m = symbol("lower_row")
    if n == 0 or m == 0 or start + n != second:
        raise ValueError("caller and callee are not the same adjacent checked window")
    size = n + m
    seg = unique([p for p in ph if p[0] == 1 and p[6] & 1 and
                  p[2] <= entry < p[2]+p[4] and p[2] <= start <= start+size <= p[2]+p[4]],
                 "executable, file-backed segment")
    off = seg[1] + start - seg[2]
    return data, off, size, start

def verify(elf, lean):
    data, off, n, pc = window(elf)
    lit = re.search(r"def code : List Nat := \[(.*?)\]", lean.read_text(), re.S)
    if not lit:
        raise ValueError("Lean exact-byte array missing")
    expected = bytes(int(s.strip(),0) for s in lit.group(1).split(",") if s.strip())
    if expected != data[off:off+n]:
        raise ValueError("firmware instruction bytes differ from the Lean certificate")
    print(json.dumps({"elf_sha256":hashlib.sha256(data).hexdigest(),"window_sha256":
        hashlib.sha256(expected).hexdigest(),"window_bytes":n,"entry":hex(pc)}))
    return data, off

def boot(qemu, elf):
    expected = [b"R2R %08x"%n for n in (0,0,0,0x1fffff,0x1ffffe,0xffffffff,0xffffffff,0xffffffff)]
    argv = [qemu, "-M", "esp32c3", "-nographic", "-nic", "none", "-device",
            f"loader,file={elf},cpu-num=0"]
    capture = bytearray()
    with subprocess.Popen(argv,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as p:
        try:
            with selectors.DefaultSelector() as sel:
                sel.register(p.stdout, selectors.EVENT_READ)
                deadline = time.monotonic()+25
                while time.monotonic() < deadline:
                    if not sel.select(timeout=0.25):
                        continue
                    chunk = p.stdout.read1(4096)
                    if not chunk:
                        break
                    capture.extend(chunk)
                    if capture.count(b"R2R ") > 8 or len(capture)>65536:
                        raise ValueError("non-linear or excessive emulator output")
                    if capture.count(b"\n") >= 8 and capture.replace(b"\r",b"").endswith(expected[-1]+b"\n") \
                            and capture.count(b"R2R ") == 8:
                        break
        finally:
            if p.poll() is None:
                p.terminate()
                try:
                    p.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    p.kill()
    rows = [s for s in capture.splitlines() if s.startswith(b"R2R ")]
    if rows != expected:
        raise ValueError(f"wrong emulator transcript: {capture!r}")
    return [s.decode() for s in rows]

def main():
    elf, lean, qemu = Path(sys.argv[1]).resolve(), Path(sys.argv[2]), sys.argv[3]
    data, off = verify(elf, lean)
    # Flip the bit that changes srli's shift from 21 to 20. Mutation is in scratch.
    changed = bytearray(data)
    changed[off+4] ^= 0x10
    mutant = elf.with_name("changed-shift.elf")
    mutant.write_bytes(changed)
    try:
        verify(mutant, lean)
    except ValueError as exc:
        if str(exc) != "firmware instruction bytes differ from the Lean certificate":
            raise
        print("changed executable rejected")
    else:
        raise ValueError("changed instruction accepted")
    print("\n".join(boot(qemu, elf)))

if __name__ == "__main__":
    main()
