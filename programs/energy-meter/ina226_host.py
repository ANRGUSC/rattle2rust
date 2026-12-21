"""Optional Linux acquisition bridge for two INA226 monitors.

Sensors must already be configured for continuous bus/shunt voltage conversion.
The user supplies each actual calibrated shunt resistance in microohms.
Acquisition is outside the verified firmware boundary.
"""
import argparse
import time
from serial_protocol import frame, parse, update

def power_mw(bus_raw:int, shunt_raw:int, shunt_uohm:int)->int:
    # TI INA226 registers: bus voltage 1.25 mV; shunt voltage 2.5 uV.
    # Shunt voltage is signed. Nonnegative load consumption only.
    if not 0<=bus_raw<0x8000 or not 0<=shunt_raw<0x8000 or shunt_uohm<=0:
        raise ValueError("unexpected voltage, reversed current, or invalid shunt")
    return (25*bus_raw*shunt_raw)//(8*shunt_uohm)

def read16(bus,address,register):
    data=bus.read_i2c_block_data(address,register,2)
    if len(data)!=2:raise IOError("short INA226 register read")
    return (data[0]<<8)|data[1]

def power(bus,address,res):
    return power_mw(read16(bus,address,2),read16(bus,address,1),res)

def run(bus,port,addresses,resistances,period_ms,count):
    # Do not retry an uncertain meter transaction.
    while True:
        line=port.readline()
        if not line:raise TimeoutError("meter READY not received")
        if line==b"READY\n":break
    total=0
    previous=time.monotonic_ns()//1_000_000
    for _ in range(count):
        time.sleep(period_ms/1000)
        left,right=(power(bus,a,r) for a,r in zip(addresses,resistances,strict=True))
        now=time.monotonic_ns()//1_000_000
        dt=now-previous;previous=now
        if not (0<=left<=25000 and 0<=right<=25000 and 1<=dt<=1000):
            raise ValueError(f"measurement outside supported bounds: {left}, {right}, {dt}")
        port.write(frame(left,right,dt))
        observed=parse(port.readline())
        total=update(total,left,right,dt)
        if observed!=total:raise ValueError("energy response mismatch")
        print(f"{left},{right},{dt},{total}",flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port",required=True)
    parser.add_argument("--baud",type=int,default=115200)
    parser.add_argument("--bus",type=int,default=1)
    parser.add_argument("--addresses",type=lambda x:int(x,0),nargs=2,required=True)
    parser.add_argument("--shunt-uohm",type=int,nargs=2,required=True)
    parser.add_argument("--period-ms",type=int,default=200)
    parser.add_argument("--samples",type=int,default=300)
    args=parser.parse_args()
    if not 1<=args.period_ms<1000 or args.samples<=0 or min(args.shunt_uohm)<=0:
        parser.error("invalid period, sample count or shunt")
    if len(set(args.addresses))!=2 or any(not 0x40<=a<=0x4f for a in args.addresses):
        parser.error("provide two distinct INA226 addresses")
    import serial
    from smbus2 import SMBus
    with SMBus(args.bus) as bus, serial.Serial(args.port,args.baud,timeout=5) as port:
        print("left_mw,right_mw,millis,total_uj")
        run(bus,port,args.addresses,args.shunt_uohm,args.period_ms,args.samples)
