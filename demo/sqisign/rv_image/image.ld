ENTRY(_start)
SECTIONS
{
    . = 0x1000;
    .text : { *(.text.start) *(.text .text.*) }
    . = ALIGN(8);
    .rodata : { *(.srodata .srodata.* .rodata .rodata.*) }
    .data : { *(.sdata .sdata.* .data .data.*) }
    .bss : { *(.sbss .sbss.* .bss .bss.*) }
    ASSERT(. < 0x40000, "image leaves too little stack space")
    /DISCARD/ : { *(.comment .eh_frame .note*) }
}
