"""Build and independently replay the energy meter leaf on actual ELF bytes."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from build import build
from boot import generate
from live_test import probe
from live_path import generate as interactive_path
from negative import controls

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"antt-c3-example"))
from firmware import window

ALLOWED = {"propext","Classical.choice","Quot.sound"}
def lean(out, name):
    p = subprocess.run([os.environ.get("LEAN","lean"),"-j1","-s","65536","-o",name+".olean","./"+name+".lean"],cwd=out,
                       env={**os.environ,"LEAN_PATH":str(out)},text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
    if p.returncode:
        raise ValueError(p.stdout[:4000])
    proofs = {}
    for n,ax in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",p.stdout):
        a=sorted(x.strip() for x in ax.split(",") if x.strip())
        if not set(a)<=ALLOWED:
            raise ValueError((n,a))
        proofs[n]=a
    if not proofs:
        raise ValueError("missing audit")
    return proofs

def certify(out,near=False,relocated=False,live=False):
    build(out,near,relocated,live)
    data=(out/"firmware.elf").read_bytes()
    pc,offset,b=window(data,"energy_step")
    for f in ("meter.rt","Meter.lean","Machine.lean"):
        shutil.copyfile(HERE/f,out/f)
    (out/"Elf.lean").write_text((HERE/"Elf.lean").read_text().replace("def codeAddress : Nat := 0",f"def codeAddress : Nat := {pc}"))
    proofs={}
    for name in ("Meter","Machine","Elf"):
        proofs.update(lean(out,name))
    evidence={}
    if live:
        evidence["protocol"]=probe(out)
        n,device_reads,sends=interactive_path(out)
        proofs.update(lean(out,"LivePath"))
        evidence["interaction"]={"steps":n,"device_reads":device_reads,"uart_writes":sends}
    else:
        steps,writes=generate(out,near)
        proofs.update(lean(out,"Boot"))
        evidence.update(steps=steps,uart_writes=writes)
    expected={"Energy."+n for n in ("parsed exact_source bounded_amount guard_correct halves_correct source_correct monotonic stream exact_until_limit runs_unique execute_code machine_source loaded linked_step linked_energy run_stream stream_unique stream_energy").split()}
    if live:
        expected |= {"Energy.LivePath."+n for n in ("loadedImage path live_path certified").split()}
    else:
        expected |= {"Energy.Boot."+n for n in ("loadedImage path boot certified").split()}
    if set(proofs)!=expected:
        raise ValueError(set(proofs)^expected)
    rejections=controls(out,offset)
    return {"rejected_mutations":rejections,"elf_sha256":hashlib.sha256(data).hexdigest(),"code_sha256":hashlib.sha256(b).hexdigest(),
            "address":hex(pc),**evidence,"source_sha256":hashlib.sha256((HERE/"meter.rt").read_bytes()).hexdigest(),"audits":proofs}

if __name__=="__main__":
    out=Path(sys.argv[1]).resolve()
    print(json.dumps([certify(out/"normal"),certify(out/"near",True,True),certify(out/"live",live=True)],indent=2))
