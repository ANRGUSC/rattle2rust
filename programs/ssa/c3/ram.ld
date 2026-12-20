/* SRAM code and data regions do not overlap through the C3's alias window. */
ENTRY(ram_start)
PHDRS { code PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); }
SECTIONS {
 . = 0x40380000;
 .cpp : { KEEP(reference.o(.text* .iram* .rtc.text*)) } :code
 .text : { KEEP(*(.boot.ram)) *(.text* .imports) . = ALIGN(4); } :code
 ASSERT(. <= 0x40390000, "IRAM overflow")
 . = 0x3fc90000;
 .rodata : { KEEP(*(.selector)) *(.rodata* .srodata* .eh_frame* .gcc_except_table*) } :data
 .data : {
    *(.data* .sdata* .rtc* .dram* .noinit*)
    . = ALIGN(4);
    ctors = .; KEEP(*(.init_array* .ctors .ctors.*)) ctors_end = .;
    bss_begin = .;
 } :data
 .bss (NOLOAD) : {
    *(.bss* .sbss* COMMON) *(.external)
    . = ALIGN(16);
    ram_end = .;
    scratch = .; . += 0x9000; scratch_limit = .;
    stack_bottom = .; . += 0x8000; stack_top = .;
 } :data
 ASSERT(. <= 0x3fcd0000, "DRAM overflow")
 /DISCARD/ : { *(.boot) }
}
