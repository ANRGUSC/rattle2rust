#!/usr/bin/env python3
"""Check the broader firmware runner, observable results, and actual ABI calls."""
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import selectors
import struct
import subprocess
import sys
import time

OUTCOMES = [0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0]
LOWER_CALLS = {
    i: [(0, 1, 0), (3, 1, 2)] if i == 2 else [(0, 0, 0), (2, 0, 2)]
    for i in range(1, 7)
}
NEEDED = {"case_dispatch", "lower_row", "is_parted", "was_loaded_alone", "is_pair"}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def binary(path, needed=NEEDED):
    data=path.read_bytes()
    if data[:7] != b"\x7fELF\x01\x01\x01":
        raise ValueError("not little-endian ELF32")
    typ,arch,_,_,phoff,shoff,_,_,phsize,phnum,shsize,shnum,_=struct.unpack_from("<HHIIIIIHHHHHH",data,16)
    if typ!=2 or arch!=243 or phsize!=32 or shsize!=40:
        raise ValueError("not a linked RISC-V executable")
    ph=[struct.unpack_from("<8I",data,phoff+i*phsize) for i in range(phnum)]
    sh=[struct.unpack_from("<10I",data,shoff+i*shsize) for i in range(shnum)]
    names={}
    for sy in sh:
        if sy[1]!=2 or sy[9]!=16:
            continue
        st=sh[sy[6]]
        for o in range(sy[4],sy[4]+sy[5],16):
            k,pc,size,inf,_,section=struct.unpack_from("<IIIBBH",data,o)
            end=data.index(0,st[4]+k,st[4]+st[5])
            name=data[st[4]+k:end].decode()
            # The linked helper is local. Match its Rust v0 path while allowing
            # a fresh crate disambiguator on rebuild.
            if "words_below" in needed and re.fullmatch(
                    r"_RNvNtCs[0-9A-Za-z]+_5shape4port11words_below", name):
                name="words_below"
            for handler in ("panic_bounds_check", "panic"):
                if handler in needed and re.fullmatch(
                        rf"_RNvNtCs[0-9A-Za-z]+_4core9panicking{len(handler)}{handler}", name):
                    name = handler
            if name not in needed or inf&15!=2 or not 0<section<len(sh):
                continue
            candidates=[s for s in ph if s[0]==1 and s[6]&1 and s[2]<=pc<pc+size<=s[2]+s[4]]
            if name in names or len(candidates)!=1:
                raise ValueError(f"ambiguous file mapping: {name}")
            start=candidates[0][1]+pc-candidates[0][2]
            names[name]=(pc,size,start)
    if names.keys()!=needed:
        raise ValueError("missing analysis symbols")
    return data,names

def run_c3(qemu,path,trace=None,intervals=None):
    argv=[qemu,"-M","esp32c3","-nographic","-nic","none",
          "-device",f"loader,file={path.resolve()},cpu-num=0"]
    if intervals is not None:
        argv+=["-accel","tcg,one-insn-per-tb=on","-dfilter",intervals]
    if trace is not None:
        argv+=["-d","cpu,exec,nochain","-D",str(trace.resolve())]
    data=bytearray()
    with subprocess.Popen(argv,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as p:
        try:
            with selectors.DefaultSelector() as s:
                s.register(p.stdout,selectors.EVENT_READ)
                deadline=time.monotonic()+25
                while time.monotonic()<deadline:
                    if not s.select(0.2):
                        continue
                    chunk=p.stdout.read1(4096)
                    if not chunk: break
                    data.extend(chunk)
                    if b"PANIC" in data or len(data)>65536:
                        raise ValueError(f"firmware failure: {data!r}")
                    if re.search(rb"^RSHAPE 0000000a [0-9a-f]{8}\r?\n",data,re.M):
                        break
        finally:
            if p.poll() is None:
                p.terminate()
                try: p.wait(timeout=2)
                except subprocess.TimeoutExpired: p.kill()
    pairs=re.findall(rb"^RSHAPE ([0-9a-f]{8}) ([0-9a-f]{8})$",data.replace(b"\r",b""),re.M)
    if [int(i,16) for i,_ in pairs]!=list(range(len(OUTCOMES))):
        raise ValueError(f"incomplete C3 UART output: {data!r}")
    return [int(r,16) for _,r in pairs]

def decode_blocks(path):
    current=None
    regs={}
    for line in path.open():
        t=re.match(r"Trace \d+: .*?\[[^/]+/([0-9a-f]+)/",line)
        if t:
            if current is not None:
                yield current,regs
            current=int(t[1],16)
            regs={}
        elif current is not None and line.startswith(" x"):
            regs.update((int(num),int(val,16)) for num,val in
                re.findall(r"x(\d+)/\w+\s+([0-9a-f]{8})\b",line))
    if current is not None:
        yield current,regs

def receipt(trace, names):
    starts={pc:name for name,(pc,_,_) in names.items()}
    case=None
    cases=[]
    observed=defaultdict(list)
    visited=Counter()
    pending=None
    for pc, regs in decode_blocks(trace):
        func=starts.get(pc)
        if func:
            visited[func]+=1
        if func=="case_dispatch":
            if pending: raise ValueError("unterminated lower_row call")
            case=regs[10]
            cases.append(case)
        if func=="lower_row":
            if pending or case is None: raise ValueError("out-of-context lower_row call")
            row,high,ret=regs[10],regs[11],regs[1]
            callers=[name for name,(start,size,_) in names.items()
                     if name in {"was_loaded_alone","is_parted"} and start<=ret<start+size]
            if len(callers)!=1 or not (0<=row<2**21 and high in (0,1)):
                raise ValueError("unexpected lower_row ABI/state")
            pending=(row,high,ret,callers[0])
        elif pending and pc==pending[2]:
            row,high,_,caller=pending
            observed[case].append((row,high,regs[10],caller))
            pending=None
    if pending or cases!=list(range(len(OUTCOMES))):
        raise ValueError("incomplete trace of expanded cases")
    if {i:[xs[:3] for xs in arr] for i,arr in observed.items()}!=LOWER_CALLS:
        raise ValueError(f"compiled lower_row input/result trace drift: {observed}")
    if any([call[3] for call in calls]!=["was_loaded_alone","is_parted"] for calls in observed.values()):
        raise ValueError("lower_row call-site provenance drift")
    if visited["is_parted"]!=22 or visited["is_pair"] < 12:
        raise ValueError(f"upstream decision functions not reached: {visited}")
    return dict(calls=observed, entry_hits=visited)

def main():
    elf,source,qemu=Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3]
    data,names=binary(elf)
    _,size,start=names["lower_row"]
    plain=re.search(r"def code : List Nat := \[(.*?)\]",source.read_text(),re.S)
    if plain is None:
        raise ValueError("missing Lean instruction literal")
    byte_window=bytes(int(x.strip(),0) for x in plain[1].split(",") if x.strip())
    callee=byte_window[24:]
    if size!=10 or data[start:start+size]!=callee:
        raise ValueError("expanded ELF callee does not match the modular proof")
    trace=elf.with_suffix(".qemu.trace")
    actual=run_c3(qemu,elf,trace)
    if actual!=OUTCOMES:
        raise ValueError(f"expanded C3 behavior changed: {actual}")
    story=receipt(trace,names)
    altered=bytearray(data)
    # c.beqz a1 -> c.bnez a1 in the certified ten-byte lower_row slice.
    altered[start+1]^=0x20
    mutant=elf.with_name("shape-changed-branch.elf")
    mutant.write_bytes(altered)
    different=run_c3(qemu,mutant)
    expected_bad=[0]*len(OUTCOMES)
    if different!=expected_bad or different==actual:
        raise ValueError(f"changed executable control did not fail the shape policy: {different}")
    dest=elf.with_suffix(".json")
    dest.write_text(json.dumps({
        "elf_sha256":digest(data),"callee_sha256":digest(callee),"callee_bytes":size,
        "trace_sha256":digest(trace.read_bytes()),"uart_masks":actual,"changed_elf_masks":different,
        **story
    },indent=2)+"\n")
    print(f"Expanded C3: {len(actual)}/11 UART masks; 12 ABI calls, exact callee bytes; changed callee rejected by differential oracle. {dest}")

if __name__=="__main__":
    main()
