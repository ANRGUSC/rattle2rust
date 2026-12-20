ENTRY(_start)
PHDRS { code PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); }
SECTIONS {
 . = 0x10000;
 .cpp : { KEEP(reference.o(.text* .iram* .rtc.text*)) } :code
 .translated : { *(.text.translated) } :code
 .text : { *(.boot .text* .imports) } :code
 .rodata : { *(.rodata* .srodata* .eh_frame* .gcc_except_table*) } :code
 ASSERT(. < 0x100000, "code overflow")
 . = 0x100000;
 .data : {
    *(.data* .sdata* .rtc* .dram* .noinit*)
    . = ALIGN(4);
    ctors = .; KEEP(*(.init_array* .ctors .ctors.*)) ctors_end = .;
 } :data
 .bss (NOLOAD) : {
    *(.bss* .sbss* COMMON) *(.external)
    . = ALIGN(16);
    ram_end = .;
 } :data
 .local 0x300000 (NOLOAD) : {
    scratch = .; . += 0x40000; scratch_limit = .;
    stack_bottom = .; . += 0x40000; stack_top = .;
 } :data
 ASSERT(ram_end <= 0x300000, "data overflow")
}
