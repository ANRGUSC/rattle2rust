"""Link an open sketch with a bounded ABI test harness. No physical SDK behavior."""

from collect import *
from elftools.elf.elffile import ELFFile


def scaffold(d, mode=0, response=None):
    # Distinguish calls from global objects using relocation types, not C++ spelling.
    names = set()
    called = set()
    with (d / "sketch.o").open("rb") as f:
        elf = ELFFile(f)
        tab = elf.get_section_by_name(".symtab")
        uart = bool(tab.get_symbol_by_name("_Z17onReceiveFunctionv"))
        names = {
            s.name
            for s in tab.iter_symbols()
            if s.name and s["st_shndx"] == "SHN_UNDEF"
        }
        for sec in elf.iter_sections():
            if sec["sh_type"] == "SHT_RELA":
                for rel in sec.iter_relocations():
                    if rel["r_info_type"] in (17, 18, 19):
                        called.add(tab.get_symbol(rel["r_info_sym"]).name)
    asm = [""".section .boot,"ax"
.global _start
_start:
 li sp,0x80000
 li tp,PROFILE
 li gp,128
 la s0,ctors
 la s1,ctors_end
1:
 beq s0,s1,2f
 lw t0,0(s0)
 addi s0,s0,4
 jalr t0
 j 1b
2:
 call _Z5setupv
 call _Z4loopv
 call _Z4loopv
 li gp,-1
 j stop
.section .finish,"ax"
 li a0,1
 li a1,0x20000
 li a2,0x60000
 li a7,64
 ecall
 li a0,0
 li a7,93
 ecall"""]
    asm[0] = asm[0].replace("PROFILE", str(min(mode, 1)))
    names -= set("memcpy memset memmove strlen".split())
    if mode == 2 and "rmtTransmitCompleted" in names:
        asm[0] = asm[0].replace("li gp,128", "li gp,1024")
    if uart:
        asm[0] = asm[0].replace("li gp,128", "li gp,1024")
        asm.append(".section .bss\n.balign 4\nrx: .space 8")
    for name in sorted(names):
        if name == "g_model":
            import re

            model = (SDK / ROWS[int(d.name) - 1]["path"]).with_name("model.cpp")
            data = re.findall(
                r"0x[0-9a-fA-F]{2}",
                model.read_text().split("g_model[] = {")[1].split("}")[0],
            )
            asm.append(
                '.section .rodata,"a"\n.balign 8\n.global g_model\ng_model: .byte '
                + ",".join(data)
            )
            continue
        if name not in called:
            asm.append(
                f'.section .external,"aw",@nobits\n.balign 16\n.global {name}\n{name}: .space 1024'
            )
            continue
        # gp is reserved for the harness. No GP relaxation is allowed.
        asm.append(
            f'.section .imports,"ax"\n.global {name}\n{name}:\n addi gp,gp,-1\n beqz gp,stop'
        )
        if response is not None:
            model = response(name)
            if model is not None:
                asm.append(model + "\n li a1,0\n ret")
                continue
        if name in (
            "abort",
            "exit",
            "esp_deep_sleep",
            "esp_deep_sleep_start",
            "esp_restart",
            "_ZN8EspClass7restartEv",
            "__cxa_throw",
            "__assert_func",
            "_ZSt9terminatev",
        ):
            asm.append(" li gp,-2\n j stop")
        elif uart and name in (
            "_ZN14HardwareSerial5writeEPKhj",
            "uart_send_msg_with_break",
        ):
            asm.append(""" beqz tp,1f
 la t0,rx
 sw a1,0(t0)
 sw a2,4(t0)
 addi sp,sp,-16
 sw ra,12(sp)
 sw a2,8(sp)
 call _Z17onReceiveFunctionv
 lw ra,12(sp)
 lw a0,8(sp)
 addi sp,sp,16
 ret
1: li a0,0""")
        elif uart and name == "_ZN14HardwareSerial9availableEv":
            asm.append(" la t0,rx\n lw a0,4(t0)")
        elif uart and name == "_ZN14HardwareSerial4readEv":
            asm.append(""" la t0,rx
 lw t1,0(t0)
 lw t2,4(t0)
 li a0,-1
 beqz t2,1f
 lbu a0,0(t1)
 addi t1,t1,1
 addi t2,t2,-1
 sw t1,0(t0)
 sw t2,4(t0)
1:""")
        elif name == "__cxa_guard_acquire":
            asm.append(" li a0,1")
        elif "MicroInterpreter5input" in name or "MicroInterpreter6output" in name:
            asm.append(
                " lui a0,0x3d\n addi t0,a0,128\n sw t0,0(a0)\n sw t0,4(a0)\n sw t0,16(a0)\n li t0,0x3f800000\n sw t0,8(a0)"
            )
        elif name == "esp_camera_sensor_get":
            asm.append(" lui a0,0x3c\n la t0,empty_callback\n sw t0,64(a0)")
        elif name.startswith("_ZN6StringC") or "toStringEv" in name:
            asm.append(" lui t0,0x3e\n sw t0,0(a0)\n sw zero,4(a0)\n sw zero,8(a0)")
        elif "NetworkClientC" in name:
            asm.append(" la t0,empty_vtable\n sw t0,0(a0)")
        elif name in ("_Znwj", "_Znaj", "malloc", "calloc"):
            asm.append(" slli a0,gp,10\n lui t0,0x40\n add a0,a0,t0")
        elif "millis" in name or "micros" in name:
            asm.append(" li a0,128\n sub a0,a0,gp\n slli a0,a0,12")
        elif (
            name in ("memcpy", "memset", "memmove", "strcpy", "strcat")
            or "StringaS" in name
        ):
            asm.append(" nop")
        elif "statusEv" in name and "WiFi" in name:
            asm.append(" li a0,3")
        elif "available" in name or "Available" in name or "cvbEv" in name:
            asm.append(" li a0,0")
        elif any(
            x in name
            for x in (
                "begin",
                "connect",
                "attach",
                "init",
                "read",
                "Read",
                "isConnected",
                "enabled",
                "write",
                "send",
                "mount",
                "print",
                "isReady",
            )
        ):
            asm.append(" mv a0,tp")
        else:
            asm.append(" li a0,0")
        asm.append(" li a1,0\n ret")
    (d / "imports.json").write_text(json.dumps(sorted(names & called)))
    (d / "env.S").write_text("\n".join(asm) + "\n")
    subprocess.run(
        [
            P + "gcc",
            "-march=rv32im",
            "-mabi=ilp32",
            "-mno-relax",
            "-nostdlib",
            "-Wl,--no-relax",
            "-T",
            HERE / "map.ld",
            "env.S",
            HERE / "runtime.S",
            "sketch.o",
            "-o",
            f"ref{mode}",
        ],
        cwd=d,
        check=True,
    )


if __name__ == "__main__":
    for i in select(sys.argv[1]):
        for mode in (0, 1):
            scaffold(OUT / f"{i:03}", mode)
