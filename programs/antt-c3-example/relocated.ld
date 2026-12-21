/* Independent placements force new absolute and PC-relative immediates.
   Swap the leaf order and separate them from each other and the samples. */
ENTRY(_start)
PHDRS { exec PT_LOAD FLAGS (5); }
SECTIONS {
 . = 0x40382000;
 .text : {
   KEEP(*(.text.entry))
   . = ALIGN(0x40);
   *(.text.firmware_main)
   . = ALIGN(0x200);
   *(.text.r2r_weighted)
   . = ALIGN(0x80);
   *(.text.r2r_advance)
   *(.text .text.*)
   . = ALIGN(0x400);
   *(.rodata .rodata.*)
 } :exec
 /DISCARD/ : { *(.eh_frame*) *(.comment) }
}
