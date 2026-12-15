"""Build matching release and experimental native libraries in a study directory."""

import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
INTERPRETER = HERE.parents[1] / "interpreter"


def build(output, with_program_header=False):
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="regscript-normalized-build-") as temporary:
        work = Path(temporary)
        compiler = shlex.split(os.environ.get("CC", "cc"))
        flags = shlex.split(os.environ.get("CFLAGS", "-O2"))
        variants = {"baseline": (), "candidate": ("candidate.patch", "site.patch")}
        if with_program_header:
            variants["header"] = ("program_header.patch",)
        for name, patches in variants.items():
            source = INTERPRETER
            if patches:
                source = work / name
                shutil.copytree(INTERPRETER, source, ignore=shutil.ignore_patterns("build", "__pycache__", ".DS_Store"))
                for patch in patches:
                    subprocess.run(["patch", "-s", "-p1", "-i", HERE / patch], cwd=source, check=True)
            objects = work / (name + "-objects")
            command = ["make", "-s", "-C", source, "native", f"BUILD={objects}"]
            if patches:
                # The historical normalized scanner uses release operand readers.
                # The header study also needs the variant's directory reader.
                scanner_source = source if name == "header" else INTERPRETER
                scanner = work / (name + "-scan.o")
                subprocess.run([*compiler, *flags, "-std=c11", "-fPIC", "-I", scanner_source,
                                "-c", HERE / "static_scan.c", "-o", scanner], check=True)
                command.append(f"LDFLAGS={os.environ.get('LDFLAGS', '')} {scanner}")
            subprocess.run(command, check=True)
            shutil.copy2(objects / "libregister_native.so", output / (name + ".so"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--with-program-header", action="store_true",
                        help="also build the committed contribution header study")
    args = parser.parse_args()
    build(args.output, args.with_program_header)
