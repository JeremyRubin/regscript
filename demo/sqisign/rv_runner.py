"""Run a decoded benchmark leaf with a 64-bit work limit.

    python3 demo/sqisign/rv_runner.py program.bin stream.bin DIGEST_HEX --ticks 100000000000
    python3 demo/sqisign/rv_runner.py program.bin signature.bin --tx context.bin control.bin --ticks 10000000000

With --tx the host authenticates the decoded program and computes transaction
digests. A supplied digest bypasses authentication. The JSON receipt measures
VM execution with an explicit benchmark budget. The caller checks the physical
witness size and transaction reservation separately.
"""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
INTERPRETER = HERE.parents[1] / "interpreter"
SOURCES = ("workspace.c", "memory.c", "values.c", "policy.c", "hash.c", "sha256.c")
INCLUDES = ("deques.inc", "routines.inc", "deque_program.inc", "policy.h",
            "internal.h", "register_script.h", "sha256.h", "verify.c")


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"native interpreter layout changed near {before!r}")
    return source.replace(before, after)


def build_runner(directory):
    directory.mkdir(parents=True, exist_ok=True)
    binary = directory / "rv_runner"
    files = [INTERPRETER / name for name in (*SOURCES, *INCLUDES)]
    files.append(INTERPRETER.parent / "web/wasm/one_input_host.h")
    driver = HERE / "rv_runner.c"
    if binary.exists() and all(path.stat().st_mtime_ns < binary.stat().st_mtime_ns
                               for path in [*files, driver, Path(__file__)]):
        return binary
    with TemporaryDirectory(dir=directory) as temp:
        build = Path(temp)
        for path in [*files, driver]:
            shutil.copyfile(path, build / path.name)
        internal = build / "internal.h"
        source = replace_once(internal.read_text(), "RsResult result;",
                              "struct { uint64_t spent, remaining, dispatches, hash_calls, hash_blocks; bool exhausted; } result;")
        source = replace_once(source, "if (n > m->result.remaining) return false;",
                              "if (n > m->result.remaining) { m->result.exhausted = true; return false; }")
        internal.write_text(source.replace("(uint32_t)n;", "n;"))
        # Retain the native scan, directory builder and instruction walker.
        # The ordinary transaction entry points use a 32-bit admission balance.
        verify = build / "verify.c"
        prefix, marker, _ = verify.read_text().partition('#include "deque_program.inc"')
        if not marker:
            raise ValueError("missing declared-bank interpreter")
        verify.write_text(prefix + marker + "\n")
        # A structural SUCCESS would bypass the signature equation entirely.
        deque = build / "deque_program.inc"
        deque.write_text(replace_once(deque.read_text(), "return status == SUCCESS_MARKER;", "return false;"))
        subprocess.run([os.getenv("CC", "cc"), "-std=c11", "-O3", "-DNDEBUG",
                        "-o", "rv_runner", driver.name, *SOURCES], check=True, cwd=build)
        (build / "rv_runner").replace(binary)
    return binary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path)
    parser.add_argument("stream", type=Path)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("digest", nargs="?", help="32-byte SIGHASH_DEFAULT digest, in hex")
    source.add_argument("--tx", nargs=2, type=Path, metavar=("CONTEXT", "CONTROL"),
                        help="authenticate the leaf using an exported one-input fixture")
    parser.add_argument("--ticks", type=int, required=True)
    parser.add_argument("--build-dir", type=Path, default=HERE.parents[1] / "build/sqisign")
    args = parser.parse_args()
    binary = build_runner(args.build_dir.resolve())
    signing = ["--tx", *args.tx] if args.tx else [args.digest]
    sys.exit(subprocess.call([binary, args.program, args.stream, *signing, str(args.ticks)]))
