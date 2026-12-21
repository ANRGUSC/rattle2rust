"""Independent live UART checks with malformed frames and seeded readings."""
import hashlib
import os
from pathlib import Path
from random import Random
import selectors
import subprocess
import time
from serial_protocol import frame, parse, update

def probe(out):
    path=out/"firmware.elf"
    p=subprocess.Popen([os.environ.get("QEMU","qemu-system-riscv32"),"-M","esp32c3",
        "-nographic","-nic","none","-device",f"loader,file={path},cpu-num=0"],
        stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    sel=selectors.DefaultSelector();sel.register(p.stdout,selectors.EVENT_READ)
    pending=bytearray()
    def line():
        deadline=time.monotonic()+5
        while b"\n" not in pending:
            if time.monotonic()>=deadline:raise TimeoutError("UART response")
            if sel.select(.1):
                chunk=p.stdout.read1(4096)
                if not chunk:raise EOFError("UART closed")
                pending.extend(chunk)
        n=pending.index(10)+1
        result=bytes(pending[:n]);del pending[:n];return result
    rng=Random(42026)
    valid=[(25000,25000,1000)]*100+[(0,0,1),(1,2,5),(25000,0,1000)]
    valid.extend((rng.randrange(25001),rng.randrange(25001),rng.randrange(1,1001)) for _ in range(100))
    invalid=[(25001,0,1),(0,25001,1),(0,0,0),(1,1,1001),(0xffffffff,0,1)]*5
    cases=[(frame(*s),s) for s in valid+invalid]
    cases.extend((x,None) for x in (b"\n",b"g"*24+b"\n",b"1"*23+b"\n",
                 b"2"*25+b"\n",b"3"*80+b"\n",b"00000001000000020000000f\r\n"))
    rng.shuffle(cases)
    total=0; responses=[]
    try:
        ready=line()
        if ready==b"Not initializing SPI Flash\n":ready=line()
        if ready!=b"READY\n":raise ValueError(ready)
        for data,sample in cases:
            p.stdin.write(data);p.stdin.flush()
            response=line();responses.append(response)
            if sample is None:
                if response!=b"ERR\n":raise ValueError(response)
            else:
                total=update(total,*sample)
                if parse(response)!=total:raise ValueError((sample,response,total))
        if total<=2**32:raise ValueError("test did not cross 32-bit boundary")
    finally:
        p.terminate();p.wait(timeout=3)
    (out/"live.uart").write_bytes(b"READY\n"+b"".join(responses))
    return {"valid":len(valid),"invalid":len(invalid),"malformed":len(cases)-len(valid)-len(invalid),
            "total_uj":total,"uart_sha256":hashlib.sha256(b"".join(responses)).hexdigest()}
