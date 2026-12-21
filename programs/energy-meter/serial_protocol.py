"""Transport for real readings (mW, mW, ms). No timeout retry: reset or
reconciliation is required after a lost acknowledgment."""
import csv
import sys

MAX = 2**64-1
def update(total,left,right,millis):
    if 0<=left<=25000 and 0<=right<=25000 and 1<=millis<=1000:
        return min(MAX,total+(left+right)*millis)
    return total

def frame(left,right,millis):
    values=(left,right,millis)
    if any(type(x) is not int or not 0<=x<2**32 for x in values):
        raise ValueError("expected three u32 values")
    return ("".join(f"{x:08x}" for x in values)+"\n").encode("ascii")

def parse(line):
    if len(line)!=24 or not line.startswith(b"ENERGY ") or line[-1:]!=b"\n":
        raise ValueError(f"unexpected response {line!r}")
    digits=line[7:-1]
    if any(b not in b"0123456789abcdef" for b in digits):
        raise ValueError("invalid energy")
    return int(digits,16)

def send_csv(port,records):
    # Opening a serial port may reset a physical development board. Require
    # the application READY marker; never silently assume an existing total.
    while True:
        line=port.readline()
        if not line: raise TimeoutError("meter READY not received")
        if line==b"READY\n":break
    total=0
    for row in csv.DictReader(records):
        sample=tuple(int(row[key]) for key in ("left_mw","right_mw","millis"))
        port.write(frame(*sample))
        got=parse(port.readline())
        total=update(total,*sample)
        if got!=total: raise ValueError(f"meter disagrees: {got} != {total}")
        print(f"{total} uJ",flush=True)

if __name__=="__main__":
    # pyserial is needed only for a physical serial connection.
    import serial
    with serial.Serial(sys.argv[1],int(sys.argv[2]),timeout=5) as port:
        with open(sys.argv[3],newline="") as readings:
            send_csv(port,readings)
