"""Sample native TAKE storage and SIGSITE layout kernels on one thread."""

from argparse import ArgumentParser
import ctypes as C
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shlex
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from fixture import ROOT, fips_fixture


HERE = Path(__file__).resolve().parent


def samples(run, repeats, work):
    run()  # warmup
    costs = [run() / repeats for _ in range(9)]
    return dict(iterations=repeats, cpu_ns_per_call=[round(x, 3) for x in costs],
                release_units=work, median_ns_per_unit=round(median(costs) / work, 3))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path, nargs="*",
                        help="additional valid 0xda binaries or generated playground fixture JSON")
    args = parser.parse_args()
    compiler = shlex.split(os.environ.get("CC", "cc"))
    native = ROOT / "interpreter"
    core = [native / (name + ".c") for name in ("workspace", "memory", "values", "hash", "policy", "pages")]
    report = dict(machine=platform.platform(), compiler=subprocess.check_output(
        [*compiler, "--version"], text=True).splitlines()[0], take=[], layout=[])
    with TemporaryDirectory() as temp:
        build = Path(temp) / "memory-cost.so"
        subprocess.run([*compiler, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror",
                        "-shared", "-fPIC", HERE / "memory_cost.c", *core, "-o", build], check=True)
        lib = C.CDLL(str(build))
        lib.sample_take.restype = lib.sample_layout.restype = C.c_uint64
        lib.sample_take.argtypes = [C.c_uint, C.c_uint, C.c_uint]
        lib.sample_layout.argtypes = [C.c_char_p, C.c_size_t, C.c_uint, C.POINTER(C.c_size_t)]
        for width in (1, 8, 32, 520):
            for age in (0, 1, 16, 256):
                repeats = max(64, min(100_000, 10_000_000 // ((age + 1) * width)))
                work = 1 + (1 + age) * ((width + 7) // 8)
                row = samples(lambda: lib.sample_take(width, age, repeats), repeats, work)
                report["take"].append(dict(width=width, age=age, **row))
        cases = [("FIPS", fips_fixture().program)]
        for path in args.program:
            program = (bytes.fromhex(json.loads(path.read_bytes())["programHex"])
                       if path.suffix == ".json" else path.read_bytes())
            cases.append((path.parent.name + "/" + path.name, program))
        for name, program in cases:
            size = C.c_size_t()
            repeats = max(16, min(32768, 8_000_000 // len(program)))
            def scan():
                return lib.sample_layout(program, len(program), repeats, C.byref(size))
            scan()
            work = 1 + (size.value + 7) // 8
            report["layout"].append(dict(name=name, program_sha256=sha256(program).hexdigest(),
                                         main_bytes=size.value, **samples(scan, repeats, work)))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
