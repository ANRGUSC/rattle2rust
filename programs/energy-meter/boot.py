"""Replay actual QEMU register traces as kernel-checked RV32 transitions."""
import os
from pathlib import Path
import selectors
import struct
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"antt-c3-example"))
from step_trace import frames, signed
from build import NORMAL, NEAR_LIMIT

def capture(out):
    qemu=os.environ.get("QEMU","qemu-system-riscv32")
    trace=out/"firmware.trace"
    cmd=[qemu,"-M","esp32c3","-accel","tcg,one-insn-per-tb=on","-nographic","-nic","none",
         "-device",f"loader,file={out/'firmware.elf'},cpu-num=0","-d","cpu,exec,nochain","-D",str(trace)]
    p=subprocess.Popen(cmd,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    data=b""
    try:
        sel=selectors.DefaultSelector();sel.register(p.stdout,selectors.EVENT_READ)
        deadline=time.monotonic()+15
        while time.monotonic()<deadline and not data.endswith(b"END\n"):
            if sel.select(.2):
                chunk=p.stdout.read1(4096)
                if not chunk: break
                data+=chunk
        time.sleep(.1)
    finally:
        p.terminate();p.wait(timeout=3)
    (out/"firmware.uart").write_bytes(data.removeprefix(b"Not initializing SPI Flash\n"))
    return frames(trace.read_text())

def logs(x,r):
    def bits(i,n):return (x>>i)&((1<<n)-1)
    q=x&3;rd=bits(7,5);a=bits(15,5);b=bits(20,5)
    if q==3:
        op=x&127;f=bits(12,3)
        if op==3 and f==2: return (r[a]+signed(x>>20,12))%2**32,None
        if op==0x23 and f==2: return None,((r[a]+signed((x>>25)*32+rd,12))%2**32,r[b])
    else:
        x&=65535;f=x>>13
        if q==0 and f in (2,6):
            p=(r[8+bits(7,3)]+4*bits(6,1)+8*bits(10,3)+64*bits(5,1))%2**32
            return (p,None) if f==2 else (None,(p,r[8+bits(2,3)]))
        if q==2 and f==6:
            p=(r[2]+4*bits(9,4)+64*bits(7,2))%2**32
            return None,(p,r[bits(2,5)])
    return None,None

def generate(out,near=False):
    blob=(out/"firmware.elf").read_bytes()
    _,off,entry,_,size,*_=struct.unpack_from("<8I",blob,52)
    segment=blob[off:off+size]
    states=capture(out)
    # A witness stops at arrival at the first WFI.
    n=next(i for i,(pc,r) in enumerate(states) if int.from_bytes(segment[pc-entry:pc-entry+4],"little")==0x10500073)
    states=states[:n+1]
    if states[0]!=(entry,(0,)*32): raise ValueError("unexpected entry state")
    start,readings=NEAR_LIMIT if near else NORMAL
    outtext=[f"def fixtureStart : D := {start}",
       "def fixture : List Reading := [" + ",".join(f"⟨{l},{r},{t}⟩" for l,r,t in readings)+"]",
       f"private def memory : Image := ⟨{entry},{size},{int.from_bytes(segment,'little'):#x}⟩",
       "theorem loadedImage : loadImage file = some memory := by rfl"]
    ls,ss="[]","[]"; writes=[]
    for i,(pc,r) in enumerate(states):
        bank=sum(v<<(32*j) for j,v in enumerate(r))
        outtext.append(f"private def s{i} : State := ⟨{pc:#x},{bank:#x},{ls},{ss}⟩")
        if i: outtext.append(f"private theorem t{i} : Runs memory s{i-1} s{i} 1 := .one rfl")
        if i==n:break
        x=int.from_bytes(segment[pc-entry:pc-entry+4],"little")
        a,w=logs(x,r)
        if a is not None:
            outtext.append(f"private def l{i} := {a} :: ({ls} : List Nat)");ls=f"l{i}"
        if w is not None:
            if w[0]==0x60000000:writes.append(w[1])
            outtext.append(f"private def w{i} := {w} :: ({ss} : List (Nat × Nat))");ss=f"w{i}"
    if bytes(writes)!=(out/"firmware.uart").read_bytes():raise ValueError("UART trace mismatch")
    def join(lo,hi):
        if hi-lo==1:return f"t{hi}"
        mid=(lo+hi)//2
        return f"(.join {join(lo,mid)} {join(mid,hi)})"
    outtext += [f"private def finalState : State := s{n}",
                f"theorem path : Runs memory (start memory.origin) finalState {n} := {join(0,n)}"]
    text=(HERE/"Boot.lean").read_text().replace("-- Insert generated concrete witness declarations here.","\n".join(outtext)).replace("COUNT",str(n))
    (out/"Boot.lean").write_text(text)
    return n,len(writes)

if __name__=="__main__":
    print(generate(Path(sys.argv[1]).resolve(),"--near" in sys.argv))
