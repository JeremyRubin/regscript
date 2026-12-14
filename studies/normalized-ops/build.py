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


def build(output):
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="regscript-normalized-build-") as temporary:
        work = Path(temporary)
        candidate = work / "candidate"
        shutil.copytree(INTERPRETER, candidate, ignore=shutil.ignore_patterns("build", "__pycache__", ".DS_Store"))
        for patch in ("candidate.patch", "site.patch"):
            subprocess.run(["patch", "-s", "-p1", "-i", HERE / patch], cwd=candidate, check=True)
        compiler = shlex.split(os.environ.get("CC", "cc"))
        flags = shlex.split(os.environ.get("CFLAGS", "-O2"))
        scanner = work / "static_scan.o"
        subprocess.run([*compiler, *flags, "-std=c11", "-fPIC", "-c", HERE / "static_scan.c",
                        "-o", scanner], check=True)
        for name, source in (("baseline", INTERPRETER), ("candidate", candidate)):
            objects = work / (name + "-objects")
            command = ["make", "-s", "-C", source, "native", f"BUILD={objects}"]
            if name == "candidate":
                command.append(f"LDFLAGS={os.environ.get('LDFLAGS', '')} {scanner}")
            subprocess.run(command, check=True)
            shutil.copy2(objects / "libregister_native.so", output / (name + ".so"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    build(parser.parse_args().output)
