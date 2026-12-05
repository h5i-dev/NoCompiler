/* main at 0x11104 and f at 0x11120, the addresses of RelTests/WalkZoneToy. */
ENTRY(_start)
PHDRS { text PT_LOAD FILEHDR PHDRS FLAGS(5); }
SECTIONS {
  . = 0x11000 + SIZEOF_HEADERS;
  .text 0x11104 : { *(.text) } :text
  /DISCARD/ : { *(.comment) *(.riscv.attributes) }
}
