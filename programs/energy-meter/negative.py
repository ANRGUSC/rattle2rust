"""Fail closed when source, contract or deployed machine bytes change."""
import os
from pathlib import Path
import subprocess

def reject(folder:Path,module:str,file:Path,change,marker:str):
    raw=file.read_bytes()
    modified=change(raw)
    if raw==modified:raise ValueError("ineffective mutation")
    try:
        file.write_bytes(modified)
        p=subprocess.run([os.environ.get("LEAN","lean"),"-j1","-s","65536","./"+module+".lean"],
                         cwd=folder,env={**os.environ,"LEAN_PATH":str(folder)},text=True,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=90)
        if p.returncode!=1 or "error:" not in p.stdout or marker not in p.stdout:
            raise ValueError("mutation did not fail for expected reason: "+p.stdout[:1200])
    finally:
        file.write_bytes(raw)

def controls(folder,offset):
    src=folder/"meter.rt";elf=folder/"firmware.elf"
    reject(folder,"Meter",src,lambda b:b.replace(b"left > 25000",b"left > 25001"),"parse source")
    reject(folder,"Meter",src,lambda b:b.replace("total ≤ result".encode(),"result ≤ total".encode()),"parse source")
    def corrupt(b):
        a=bytearray(b);a[offset]^=1;return bytes(a)
    reject(folder,"Elf",elf,corrupt,"selectCode file codeAddress")
    return 3
