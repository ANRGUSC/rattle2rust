"""Produce a proof of a concrete interactive input/output transcript.
The schedule of device status and FIFO values is explicit and local to this
trace. All CPU and stack transitions must be reconstructed by Lean."""
from pathlib import Path
import os
import selectors
import struct
import subprocess
import sys
import time
from boot import frames,logs

HERE=Path(__file__).resolve().parent
INPUT=b"000000010000000200000005\nbad\n000000030000000400000009\n"
OUTPUT=b"READY\nENERGY 000000000000000f\nERR\nENERGY 000000000000004e\n"

def capture(out):
    p=subprocess.Popen([os.environ.get("QEMU","qemu-system-riscv32"),"-M","esp32c3",
      "-accel","tcg,one-insn-per-tb=on","-nographic","-nic","none",
      "-device",f"loader,file={out/'firmware.elf'},cpu-num=0","-d","cpu,exec,nochain","-D",str(out/"interactive.trace")],
      stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    data=b""
    log=out/"interactive.trace"
    def bound():
        if log.exists() and log.stat().st_size>16*1024*1024:
            raise ValueError("interactive trace exceeded capture budget")
    try:
        sel=selectors.DefaultSelector();sel.register(p.stdout,selectors.EVENT_READ)
        deadline=time.monotonic()+5
        while not data.endswith(b"READY\n") and time.monotonic()<deadline:
            bound()
            if sel.select(.1):data+=p.stdout.read1(4096)
        if not data.endswith(b"READY\n"):raise ValueError(data)
        p.stdin.write(INPUT);p.stdin.flush()
        while not data.endswith(OUTPUT) and time.monotonic()<deadline:
            bound()
            if sel.select(.1):data+=p.stdout.read1(4096)
    finally:
        p.terminate();p.wait(timeout=3)
    if data.removeprefix(b"Not initializing SPI Flash\n")!=OUTPUT:raise ValueError(data)
    text=log.read_text()
    try:
        return frames(text)
    except ValueError:
        # SIGTERM may interrupt only the final logging block. Every retained
        # transition must still be complete and the output transcript exact.
        return frames(text.rsplit("Trace ",1)[0])

def access(x,r):
    a,w=logs(x,r)
    d=((x>>7)&31) if x&3==3 else 8+((x>>2)&7)
    if x&3==2 and ((x&65535)>>13)==2:
        d=(x>>7)&31
        a=(r[2]+((x>>12)&1)*32+((x>>4)&7)*4+((x>>2)&3)*64)%2**32
    return a,w,d

def generate(out):
    data=(out/"firmware.elf").read_bytes()
    _,off,entry,_,size,*_=struct.unpack_from("<8I",data,52);seg=data[off:off+size]
    states=capture(out)
    if states[0]!=(entry,(0,)*32):raise ValueError("unexpected entry registers")
    io=[]; received=[]; sent=[]; events=[]
    for i,(pc,r) in enumerate(states[:-1]):
        x=int.from_bytes(seg[pc-entry:pc-entry+4],"little")
        a,w,d=access(x,r)
        events.append((a,w,d))
        if a in (0x60000000,0x6000001c):
            n=states[i+1][1][d];io.append(n)
            if a==0x60000000:received.append(n)
        if w and w[0]==0x60000000:
            sent.append(w[1])
            if bytes(sent)==OUTPUT:break
    if bytes(sent)!=OUTPUT or bytes(received)!=INPUT:raise ValueError("incomplete I/O path")
    n=len(events)
    if n>10000:raise ValueError("poll trace exceeded bounded replay budget")
    decl=[f"private def memory : Image := ⟨{entry},{size},{int.from_bytes(seg,'little'):#x}⟩",
          "theorem loadedImage : loadImage file = some memory := by rfl",
          f"def deviceResponses : List Nat := {io}"]
    ls,ss,rs="[]","[]","[]"; idx=0
    for i,(pc,r) in enumerate(states[:n+1]):
        bank=sum(v<<(32*j) for j,v in enumerate(r))
        decl.append(f"private def s{i} : State := ⟨{pc:#x},{bank:#x},{ls},{ss},deviceResponses.drop {idx},{rs}⟩")
        if i:decl.append(f"private theorem t{i} : Runs memory s{i-1} s{i} 1 := .one rfl")
        if i==n:break
        a,w,d=events[i]
        if a is not None:
            decl.append(f"private def l{i} := {a} :: ({ls} : List Nat)");ls=f"l{i}"
            if a==0x60000000:
                decl.append(f"private def r{i} := {io[idx]} :: ({rs} : List Nat)");rs=f"r{i}"
            if a in (0x60000000,0x6000001c):idx+=1
        if w is not None:
            decl.append(f"private def w{i} := {w} :: ({ss} : List (Nat × Nat))");ss=f"w{i}"
    def join(a,b):
        if b-a==1:return f"t{b}"
        m=(a+b)//2;return f"(.join {join(a,m)} {join(m,b)})"
    decl.extend([f"private def finalState : State := s{n}",
       f"theorem path : Runs memory (start memory.origin deviceResponses) finalState {n} := {join(0,n)}"])
    text=(HERE/"LivePath.lean").read_text().replace("-- Insert live witnesses here.","\n".join(decl)).replace("COUNT",str(n))
    (out/"LivePath.lean").write_text(text)
    return n,len(io),len(sent)
if __name__=="__main__":print(generate(Path(sys.argv[1]).resolve()))
