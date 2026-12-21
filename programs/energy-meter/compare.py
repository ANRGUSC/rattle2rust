"""Compare reproducible reports, allowing only variation in UART poll timing."""
import json
from pathlib import Path
import sys

def normalized(path):
    data=json.loads(Path(path).read_bytes())
    for item in data:
        if "interaction" in item:
            interaction=item["interaction"]
            if not (0<interaction["steps"]<=10000 and
                    54<=interaction["device_reads"]<=interaction["steps"] and
                    interaction["uart_writes"]==58):
                raise ValueError("invalid live path counts")
            del interaction["steps"]
            del interaction["device_reads"]
    return data

if __name__=="__main__":
    if normalized(sys.argv[1])!=normalized(sys.argv[2]):
        raise SystemExit("fresh evidence differs from the committed report")
    print("All ELF, source, audit, protocol and output evidence matches.")
