ENTRY(_start)
PHDRS { exec PT_LOAD FLAGS (5); }
SECTIONS {
 . = 0x40380000;
 .text : { KEEP(*(.text.entry)) *(.text .text.*) *(.rodata .rodata.*) } :exec
 /DISCARD/ : { *(.eh_frame*) *(.comment) }
}
