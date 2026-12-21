"""Regenerate the linked RV64IM images used by Lean."""

from argparse import ArgumentParser
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent
TARGET = LEAN / "RegScript/RVImage.lean"

# The bare-metal target has no libc. Live calls need explicit linker addresses.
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
    "interpreter/memory.c": ("rs_byte", "rs_take", "rs_compact", "rs_select_site"),
    "interpreter/verify.c": ("units", "debit", "charge_repeat"),
    "interpreter/hash.c": (
        "blocks", "vector_work", "path_blocks", "path_work", "declared_path_work",
        "chain_work", "declared_chain_work",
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
    if check:
        if target.read_text() != output:
            raise SystemExit(f"{target.name} changed. Run python3 lean/check_rv64.py and recheck the proofs.")
    else:
        target.write_text(output)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        (work / "string.h").write_text(STRING_H)
        (work / "stdlib.h").write_text(STDLIB_H)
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
