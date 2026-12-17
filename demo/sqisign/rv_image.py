"""Build the complete SQIsign v3 Level I verifier as a bare RV64IM ELF."""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

REVISION = "6d017708db403bf83977fa70770fc4f7f9e9ff21"
GUEST = Path(__file__).with_suffix("")


def check_revision(source):
    revision = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
    if revision != REVISION:
        raise ValueError(f"expected SQIsign nist-v3 ({REVISION})")


def build(source, output, *, verification_source=None):
    check_revision(source)
    src = source / "src"
    groups = ("mp", "gf", "ec", "hd", "verification")
    includes = [source / "include", src / "common/generic/include",
                src / "gf/ref/p324_3/include", src / "precomp/ref/p324_3/include",
                *(src / group / "ref/include" for group in groups)]
    sources = [GUEST / "guest.c", src / "sqisign.c", src / "common/generic/fips202.c",
               src / "gf/ref/p324_3/fp_p324_3.c", src / "precomp/ref/p324_3/ec_params.c",
               src / "precomp/ref/p324_3/e0_basis.c"]
    for group in groups:
        sources.extend(sorted((src / group / "ref/lvlx").glob("*.c")))
    if verification_source is not None:
        sources[sources.index(src / "verification/ref/lvlx/verify.c")] = verification_source
    # The reference headers include hosted declarations even in verify-only builds.
    # Link-time section GC discards their unused debug, signing and test paths.
    headers = {
        "stdio.h": "int printf(const char *, ...);",
        "stdlib.h": "#include <stddef.h>\nvoid abort(void);",
        "assert.h": "#define assert(x) ((void)0)",
        "string.h": "#include <stddef.h>\nvoid *memcpy(void*,const void*,size_t);\n"
                    "void *memset(void*,int,size_t);\nvoid *memmove(void*,const void*,size_t);\n"
                    "int memcmp(const void*,const void*,size_t);",
        "inttypes.h": "#include <stdint.h>",
        "time.h": "typedef long clock_t;",
    }
    with TemporaryDirectory() as tmp:
        for name, contents in headers.items():
            (Path(tmp) / name).write_text(contents + "\n")
        subprocess.run([os.environ.get("CLANG", "clang"), "--target=riscv64-unknown-elf",
                        "-march=rv64im", "-mabi=lp64", "-msmall-data-limit=0", "-mno-relax",
                        "-Oz", "-fno-jump-tables", "-ffreestanding", "-fno-builtin", "-ffunction-sections",
                        "-fdata-sections", "-nostdlib", "-DNDEBUG", "-DRADIX_64",
                        "-DHAVE_UINT128", "-DSQISIGN_VARIANT=p324_3", "-DSQISIGN_BUILD_TYPE_REF",
                        "-DSQISIGN_GF_IMPL_REF", "-I" + tmp, *("-I" + str(p) for p in includes),
                        *sources, "-fuse-ld=lld", "-Wl,--gc-sections,--no-relax,--strip-debug",
                        "-Wl,-T," + str(GUEST / "image.ld"), "-o", output], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    build(args.source.resolve(), args.output)
