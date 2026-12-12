/* ../../../examples/deployment/layout.ld with a PT_NOTE (the build id): the file a new segment can be added to. */
PHDRS { text PT_LOAD FILEHDR PHDRS FLAGS(5); note PT_NOTE FLAGS(4); }
SECTIONS {
  . = 0x100000 + SIZEOF_HEADERS;
  .text : { *(.text) } :text
  .rodata : { *(.rodata) } :text
  .note.gnu.build-id : { *(.note.gnu.build-id) } :text :note
  /DISCARD/ : { *(.comment) *(.riscv.attributes) }
}
