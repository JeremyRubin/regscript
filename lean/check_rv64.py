"""Regenerate the linked RV64IM images used by Lean."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from shutil import which
from subprocess import run
from struct import unpack_from
from tempfile import TemporaryDirectory

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent
TARGET = LEAN / "RegScript/RVImage.lean"

# The freestanding build provides its own declarations and memory routines.
STRING_H = """#include <stddef.h>
void *memcpy(void *restrict, const void *restrict, size_t);
void *memmove(void *, const void *, size_t);
void *memset(void *, int, size_t);
int memcmp(const void *, const void *, size_t);
"""

STDLIB_H = """#include <stddef.h>
void *malloc(size_t);
void *realloc(void *, size_t);
void *calloc(size_t, size_t);
void free(void *);
"""


def compile_unit(work, source, obj):
    run([which("clang-21") or "clang", "--target=riscv64-unknown-elf", "-march=rv64im",
         "-mabi=lp64", "-std=c11", "-ffreestanding", "-nostdlibinc", "-ffunction-sections",
         "-fdata-sections", "-O2", "-DZ16_FORCE_PORTABLE", "-I", ROOT / "p2mr-program-compression",
         "-isystem", work, "-c", source, "-o", obj], cwd=work, check=True)


def link(work, source, entry, callees=(), extra=(), *, memcpy=False, memset=False):
    objects = []
    for i, unit in enumerate((source, *extra)):
        obj = f"unit{i}.o"
        compile_unit(work, unit, obj)
        objects.append(obj)

    # Accept only the named sections in order. Any other live code or
    # constant pool must fail the link, even for multi-function images.
    sections = " ".join(f"*(.text.{name})" for name in (entry, *callees))
    (work / "leaf.ld").write_text(f"""SECTIONS {{
  . = 0x10000;
  .text : {{ {sections} }}
  ASSERT({entry} == ADDR(.text), "entry is not the first instruction")
  .symtab : {{ *(.symtab) }}
  .strtab : {{ *(.strtab) }}
  .shstrtab : {{ *(.shstrtab) }}
  /DISCARD/ : {{ *(.comment .riscv.attributes .note.GNU-stack) }}
}}
""")
    # A transfer to a memory primitive leaves the image, just like a visitor call.
    host = ["--defsym=memcpy=0x12000"] if memcpy else []
    if memset:
        host.append("--defsym=memset=0x12004")
    run([which("ld.lld-21") or "ld.lld", "--gc-sections", "--no-relax", "--orphan-handling=error",
         *host, "--oformat=binary", "-e", entry, "-T", "leaf.ld", *objects, "-o", "leaf.bin"],
        cwd=work, check=True)
    image = (work / "leaf.bin").read_bytes()
    if not image or len(image) % 4:
        raise SystemExit(f"Expected a nonempty sequence of RV64IM words for {entry}")
    return image


def definition(name, image):
    lines = [", ".join(f"0x{b:02x}" for b in image[i:i+4]) for i in range(0, len(image), 4)]
    return f"def {name} : List Nat := [\n  " + ",\n  ".join(lines) + "]\n"


# Internal functions receive a linker-visible name without a C wrapper.
# Each probe is compiled independently, so identical local names are safe.
LEAVES = {
    "interpreter/memory.c": ("rs_byte", "rs_take", "rs_compact"),
    "interpreter/verify.c": ("units", "debit", "charge_repeat"),
    "interpreter/hash.c": (
        "blocks", "vector_work", "path_blocks", "declared_path_work", "declared_chain_work",
    ),
    "p2mr-program-compression/z16.c": (
        "le16", "le32", "take", "smaller", "floor_log2", "start_bits", "field",
        "advance", "look", "read_prefix", "destination", "resolve_offset",
    ),
}


def alias(work, source, name):
    entry = "probe_" + name
    probe = work / "probe.c"
    probe.write_text(
        f'#include "{source}"\n'
        f'extern __typeof__({name}) {entry} __attribute__((alias("{name}")));\n'
    )
    return probe, entry


def leaves(work):
    for source, names in LEAVES.items():
        for name in names:
            unit = ROOT / source
            first, *rest = name.split("_")
            lean = first + "".join(x.capitalize() for x in rest)
            if name == "field":
                lean = "zstdField"
            args = (unit, name) if name.startswith("rs_") else alias(work, unit, name)
            yield args[1], (lean + "Bytes", link(work, *args))


def linked(work, standalone):
    # The suffix must be exactly the code separately checked as leaves.
    # An inlined or specialized callee would break this equality.
    def image(name, unit, entry, callees, extra=()):
        code = link(work, unit, entry, callees, extra)
        suffix = b"".join(standalone[callee][1] for callee in callees)
        if not code.endswith(suffix) or len(code) == len(suffix):
            raise SystemExit(f"{entry} does not end in the standalone images of {callees}")
        return definition(name, code)

    memory = ROOT / "interpreter/memory.c"
    verify = ROOT / "interpreter/verify.c"
    yield image("skipLiteralBytes", *alias(work, verify, "skip_literal"), ("rs_take",), (memory,))
    yield image("skipVectorBytes", *alias(work, verify, "skip_vector"), ("rs_take", "rs_byte"), (memory,))
    unit, prefix = alias(work, ROOT / "p2mr-program-compression/z16.c", "read_prefix")
    yield image("z16SizeBytes", unit, "z16_size", (prefix,))
    match = alias(work, ROOT / "p2mr-program-compression/z16.c", "emit_paged_match")
    yield definition("emitPagedMatchBytes", link(work, *match, memcpy=True))
    literals = alias(work, ROOT / "p2mr-program-compression/z16.c", "copy_literals")
    yield definition("copyLiteralsBytes", link(work, *literals, memcpy=True, memset=True))
    emit = alias(work, ROOT / "p2mr-program-compression/z16.c", "emit_literals")
    yield definition("emitLiteralsBytes", link(work, *emit, memcpy=True, memset=True))


def emit(target, definitions, check):
    output = (
        "/- Generated by lean/check_rv64.py. Each row is one instruction in memory order. -/\n"
        "namespace RegScript.RV64\n\n"
        + "\n".join(definitions) + "\n"
        "end RegScript.RV64\n"
    )
    write_image(target, output, check)


def write_image(target, output, check):
    if check:
        if target.read_text() != output:
            raise SystemExit(f"{target.name} changed. Run python3 lean/check_rv64.py and recheck the proofs.")
    else:
        target.write_text(output)


# LP64 kernel entry points. Keep the optional transport decoder in the
# same address space, even though the interpreter accepts decoded spans.
PUBLIC = ("rs_verify", "rs_verify_pooled", "rs_reserve_transaction",
          "rs_workspace_create_memory", "rs_workspace_destroy", "rs_workspace_error",
          "z16_size", "z16_decode", "z16_decode_p2", "z16_plan")
MEMORY = ("memcpy", "memset", "memmove", "memcmp")
ALLOCATOR = ("malloc", "calloc", "realloc", "free")
LIBC = MEMORY + ALLOCATOR
MEMORY_BASE = 0x40000


def verifier(work, *, check=True):
    # Use the same units as the ordinary library, without aliases or probes.
    makefile = (ROOT / "interpreter/Makefile").read_text().splitlines()
    core, = (line.removeprefix("CORE = ").split() for line in makefile if line.startswith("CORE = "))
    units = [ROOT / "interpreter" / name for name in core]
    units.append(ROOT / "p2mr-program-compression/z16.c")
    objects = []
    for index, source in enumerate(units):
        obj = f"core{index}.o"
        compile_unit(work, source, obj)
        objects.append(obj)

    run([which("clang-21") or "clang", "--target=riscv64-unknown-elf", "-march=rv64im",
         "-mabi=lp64", "-c", ROOT / "interpreter/rv64/memory.S", "-o", "memory.o"],
        cwd=work, check=True)
    objects.append("memory.o")

    # Ask the linker for addresses in a separate trailer. The trailer is
    # removed before importing code and immutable data. Unexpected live
    # sections or undefined symbols fail the link.
    fields = ("ADDR(.text)", "SIZEOF(.text)", "ADDR(.rodata)", "SIZEOF(.rodata)", *PUBLIC, *LIBC)
    trailer = " ".join(f"QUAD({field})" for field in fields)
    (work / "verifier.ld").write_text(f"""SECTIONS {{
  . = 0x10000;
  .text : {{
    *(.text.rs_verify) *(.text.rs_verify_pooled) *(.text.rs_reserve_transaction)
    *(.text.verify_input) *(.text.run_deque_program)
    *(.text.rs_page_read) *(.text.rs_batch_visit) *(.text.rs_walk_step)
    *(.text .text.*)
  }}
  .rodata : {{ *(.rodata .rodata.* .srodata .srodata.*) }}
  .entries 0x40000 : {{ KEEP(*(.rs_memory.entries)) }}
  .bodies 0x40020 : {{ KEEP(*(.rs_memory.bodies)) }}
  .layout : {{ {trailer} }}
  ASSERT(rs_verify == ADDR(.text), "wrong verifier entry")
  ASSERT(ADDR(.rodata) + SIZEOF(.rodata) <= ADDR(.entries), "image overlaps memory routines")
  ASSERT(SIZEOF(.entries) == 16, "expected four one-word jumps")
  ASSERT(ADDR(.bodies) + SIZEOF(.bodies) == ADDR(.layout), "unexpected trailing bytes")
  .symtab : {{ *(.symtab) }}
  .strtab : {{ *(.strtab) }}
  .shstrtab : {{ *(.shstrtab) }}
  /DISCARD/ : {{ *(.comment .riscv.attributes .note.GNU-stack) }}
}}
""")
    run([which("ld.lld-21") or "ld.lld", "--gc-sections", "--no-relax", "--orphan-handling=error",
         *(f"--undefined={name}" for name in PUBLIC),
         *(f"--defsym={name}={0x40010 + 4*i}" for i, name in enumerate(ALLOCATOR)),
         "--oformat=binary", "-e", "rs_verify", "-T", "verifier.ld", *objects, "-o", "verifier.bin"],
        cwd=work, check=True)
    image = (work / "verifier.bin").read_bytes()
    end = len(image) - 8 * len(fields)
    base, size, const, length, *addresses = unpack_from(f"<{len(fields)}Q", image, end)
    if base != 0x10000 or size % 4 or base + size > const or const + length > MEMORY_BASE:
        raise SystemExit("invalid linked verifier layout")
    if any(image[size:const-base]) or any(image[const-base+length:MEMORY_BASE-base]):
        raise SystemExit("unexpected data between verifier sections")
    if any(a % 4 or not base <= a < base + size for a in addresses[:len(PUBLIC)]):
        raise SystemExit("public entry outside linked text")
    if addresses[len(PUBLIC):] != [MEMORY_BASE + 4*i for i in range(len(LIBC))]:
        raise SystemExit("memory or allocator entry moved")
    # Strip the linker metadata. Preserve the gap containing the four
    # allocator imports. Those addresses have no executable bodies.
    # Bind the Lean image and Unicorn tests to the same executable.
    flat = image[:end]
    write_image(TARGET.parent / "RV/Verifier/current.sha256", sha256(flat).hexdigest() + "\n", check)
    (work / "linked.bin").write_bytes(flat)
    return image[:size], const, image[const-base:const-base+length], addresses


def memory_source(work):
    data = (work / "linked.bin").read_bytes()[MEMORY_BASE - 0x10000:]
    if len(data) % 4 or data[16:32] != bytes(16):
        raise SystemExit("invalid memory library or allocator gap")
    words = unpack_from(f"<{len(data)//4}I", data)
    rows = [", ".join(f"0x{w:08x}" for w in words[i:i+4]) for i in range(0, len(words), 4)]
    return ("/- Generated by lean/check_rv64.py from the linked RV64 memory routines. -/\n"
            "namespace RegScript.RV64.SailProof.Libc\n\ndef words : List Nat := [\n  "
            + ",\n  ".join(rows) + "]\n\nend RegScript.RV64.SailProof.Libc\n")


def verifier_source(work, *, check=True):
    text, const, data, addresses = verifier(work, check=check)
    lines = [
        "/- Generated by lean/check_rv64.py. Instruction words are stored little-endian. -/",
        "namespace RegScript.RV64.Verifier", "",
    ]
    for name, address in zip((*PUBLIC, *LIBC), addresses, strict=True):
        lines.append(f"def {name} : Nat := 0x{address:x}")
    lines.extend(["", f"def dataAddress : Nat := 0x{const:x}", ""])

    def array(name, values, width, columns):
        lines.append(f"def {name} : List Nat := [")
        for i in range(0, len(values), columns):
            row = ", ".join(f"0x{x:0{width}x}" for x in values[i:i+columns])
            lines.append("  " + row + ("," if i + columns < len(values) else "]"))
        lines.append("")

    array("rodata", data, 2, 16)
    words = unpack_from(f"<{len(text)//4}I", text)
    blocks = []
    for start in range(0, len(words), 128):
        name = f"text{start:04x}"
        blocks.append(name)
        array(name, words[start:start+128], 8, 8)
    lines.append("def blocks : List (List Nat) := [")
    for i in range(0, len(blocks), 8):
        lines.append("  " + ", ".join(blocks[i:i+8]) + ("," if i + 8 < len(blocks) else "]"))
    lines.extend(["", "end RegScript.RV64.Verifier", ""])
    return "\n".join(lines)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--binary", type=Path, help="write the flat verifier image based at 0x10000")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        (work / "string.h").write_text(STRING_H)
        (work / "stdlib.h").write_text(STDLIB_H)
        write_image(TARGET.parent / "RV/Verifier/Image.lean",
                    verifier_source(work, check=args.check), args.check)
        write_image(LEAN / "sail/Libc/Words.lean", memory_source(work), args.check)
        if args.binary:
            args.binary.write_bytes((work / "linked.bin").read_bytes())
        slot = link(work, *alias(work, ROOT / "p2mr-program-compression/z16.c", "page_slot"))
        uleb = link(work, ROOT / "interpreter/memory.c", "rs_uleb32")
        emit(TARGET, [definition("slotBytes", slot), definition("ulebBytes", uleb)], args.check)
        standalone = dict(leaves(work))
        emit(TARGET.with_name("RVLeaves.lean"),
             (definition(name, code) for name, code in standalone.values()), args.check)
        emit(TARGET.with_name("RVLinkedImages.lean"), linked(work, standalone), args.check)
        memory = ROOT / "interpreter/memory.c"
        reserve = link(work, ROOT / "interpreter/verify.c", "rs_reserve_transaction",
                       ("rs_byte", "rs_uleb32"), (memory,))
        if not reserve.endswith(standalone["rs_byte"][1] + uleb):
            raise SystemExit("reservation reader images changed")
        emit(TARGET.parent / "RV/Reserve/Image.lean", [definition("reserveBytes", reserve)], args.check)
        unit, entry = alias(work, ROOT / "p2mr-program-compression/z16.c", "read_literals")
        loader = link(work, unit, entry, ("read_fse", "build_fse"), memset=True)
        emit(TARGET.parent / "RV/Load/Image.lean", [definition("readLiteralsBytes", loader)], args.check)


if __name__ == "__main__":
    main()
