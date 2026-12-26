"""Find candidate proof locations in the exact committed RV64 image."""

import json
from pathlib import Path
from subprocess import check_output, run
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "lean"))

import check_rv64 as rv


def debug_link(work, flag, *, reorder=False):
    """Keep DWARF and relocations outside the loadable release sections."""
    elf = work / "verifier.elf"

    def link_order():
        script = work / "verifier.ld"
        if reorder:
            wildcard = "*(.text .text.*)"
            early = "*(.text.rs_byte) *(.text.batch_visit) "
            script.write_text(script.read_text().replace(wildcard, early + wildcard))
        return script

    def command(args, **kwargs):
        if "-c" in args:
            return run([*args, flag], **kwargs)
        script = link_order()
        names = "abbrev addr aranges frame info line line_str loclists rnglists str str_offsets"
        extra = "".join(f"  .debug_{n} 0 : {{ *(.debug_{n}) }}\n" for n in names.split())
        script.write_text(script.read_text().replace("  /DISCARD/", extra + "  /DISCARD/"))
        args.remove("--oformat=binary")
        args[-1] = elf
        run([*args, "--emit-relocs"], **kwargs)
        run(["llvm-objcopy", "-O", "binary", elf, "verifier.bin"], **kwargs)

    (work / "string.h").write_text(rv.STRING_H)
    (work / "stdlib.h").write_text(rv.STDLIB_H)
    image = ROOT / "lean/RegScript/RV/Verifier/Image.lean"
    if rv.verifier_source(work) != image.read_text():
        raise SystemExit("Release build differs from Image.lean")
    if rv.memory_source(work) != (ROOT / "lean/sail/Libc/Words.lean").read_text():
        raise SystemExit("Release build differs from the memory library")
    if reorder:
        # Relink the original objects as a separate test image. Neither
        # generation nor checking writes to the release source tree.
        def relink(args, **kwargs):
            if "-c" not in args:
                link_order()
                return run(args, **kwargs)

        with patch.object(rv, "run", relink):
            (work / "Relink.lean").write_text(rv.verifier_source(work))
    binary = work / "verifier.bin"
    reference = binary.read_bytes()
    with patch.object(rv, "run", command):
        text, _, _, entries = rv.verifier(work)
    if binary.read_bytes() != reference:
        raise SystemExit(f"{flag} changed the linked image. Refusing to use its hints.")
    return elf, entries[0], len(text) // 4


def symbolize(elf, base, size):
    addresses = "".join(f"{base + 4*i:#x}\n" for i in range(size))
    output = check_output(["llvm-symbolizer", "--inlines", "--output-style=JSON", "-e", elf],
                          text=True, input=addresses)
    rows = [json.loads(line) for line in output.splitlines()]
    if len(rows) != size or any(int(row["Address"], 16) != base + 4*i for i, row in enumerate(rows)):
        raise SystemExit("Unexpected symbolizer output")
    return [r["Symbol"] for r in rows]


def relocations(elf):
    relocs = check_output(["llvm-readelf", "-rW", elf], text=True)
    text = relocs.partition("Relocation section '.rela.text'")[2].split("\n\n")[0]
    for line in text.splitlines():
        if "R_RISCV_" in line and "R_RISCV_RELAX" not in line:
            address, _, *fields = line.split()
            yield int(address, 16), fields
