ENTRY(_start)
PHDRS { code PT_LOAD FLAGS(5); ram PT_LOAD FLAGS(6); }
SECTIONS {
 . = 0x10000;
 .text : {
  *(.boot)
  sketch_start = .;
  sketch.o(.text* .iram*)
  sketch_end = .;
  *(.imports)
  stop = .;
 } :code
 .finish : { *(.finish) } :code
 .rodata : { *(.rodata* .srodata* .gcc_except_table* .eh_frame*) } :code
 ASSERT(. < 0x20000, "code space")
 . = 0x20000;
 .data : {
  *(.data* .sdata*) . = ALIGN(4);
  ctors = .; KEEP(*(.init_array*)) ctors_end = .;
 } :ram
 .bss (NOLOAD) : {
  *(.bss* .sbss* COMMON) *(.external)
  . = ALIGN(16);
 } :ram
 ASSERT(. < 0x3c000, "object space")
 .stack 0x60000 (NOLOAD) : { . += 0x20000; } :ram
}
