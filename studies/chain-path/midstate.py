"""Build the SHA-256 continuation study on the current declared-deque leaf."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
from shutil import copy2
from subprocess import check_output, run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parents[1] / "demo"))

from hash_routines_native import build_bench, stage
from register_deque import Routine, call_routine, deque_program
from register_fips205 import emit
from register_vm import Op, PolicyOp, policy_op, register_work_budget
from script_vm import witness_size


def build_native(directory):
    """Build the two benchmark modes and return the uncached executable and library."""
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as temp:
        source = stage(Path(temp) / "interpreter")
        flags = check_output(["pkg-config", "--cflags", "libcrypto"], text=True).strip()
        run(["make", "-s", "-C", source, "bench", "native",
             f"CPPFLAGS={os.environ.get('CPPFLAGS', '')} {flags}"], check=True)
        binary = directory / "midstate-bench"
        library = directory / "midstate.so"
        copy2(source / "build/regscript_bench", binary)
        copy2(source / "build/libregister_native.so", library)
        # The historical benchmark's authentication callback clears this
        # process-local cache on every verification, including warmups.
        cached = build_bench(source, shared_context=True)
        copy2(cached, directory / "midstate-cached-bench")
    return binary, library


def controls(binary):
    """Check digest results, charging and framing in both main and a deque routine."""
    def verify(code, stream, expected_work):
        control = b"\xdb"
        accepted = expected_work is not None
        budget = register_work_budget(witness_size([stream, code, control]))
        wire = (code.hex(), stream.hex(), control.hex(), "", "00" * 32, "2", "0",
                "4294967295", "normal" if accepted else "reject",
                str(budget - expected_work if accepted else 0))
        check_output([binary, "1"], input="\n".join(wire) + "\n", text=True)

    def read(dst, data):
        return emit(Op.READ, dst, len(data)) if data else policy_op(PolicyOp.MOVE, dst, 0x20)

    for prefix_size in (0, 64, 128):
        for tail_size in (0, 55, 56, 64, 100):
            prefix, tail = bytes(range(prefix_size)), bytes(range(tail_size))
            setup = read(0, prefix) + read(1, tail)
            body = (emit(2, 2, 1, 0) + emit(8, 3, 2, 32, 1, 1)
                    + emit(Op.VERIFY_EQUAL, 3, 0xff, 32) + sha256(prefix + tail).digest())
            # Five dispatches, two single-segment vectors, digest comparison,
            # complete prefix blocks and padding of the tail.
            ticks = 5 + 6 + 4 + prefix_size // 64 + (tail_size + 9 + 63) // 64
            verify(deque_program([], setup + body), prefix + tail, ticks)
            verify(deque_program([], setup + call_routine(0), routines=[Routine(body)]),
                   prefix + tail, ticks + 2)  # directory entry and CALL

    # Both contexts have absorbed 64 bytes. The second hash exercises the
    # cache key's state words and the read-before-write destination rule.
    body = b""
    prefixes = (bytes(64), bytes(range(64)))
    for prefix in prefixes:
        body += (read(0, prefix) + emit(2, 0, 1, 0) + emit(8, 0, 0, 32, 0)
                 + emit(Op.VERIFY_EQUAL, 0, 0xff, 32) + sha256(prefix).digest())
    verify(deque_program([], body), b"".join(prefixes), 26)

    for body in (emit(2, 1, 1, 0x11),                         # partial prefix block
                 emit(8, 1, 0x20, 32, 0),                     # short context
                 emit(2, 0, 0) + emit(8, 1, 0, 0, 0),        # zero output width
                 bytes.fromhex("b0 00 28") + bytes(39) + b"\x01" + emit(8, 1, 0, 32, 0)):
        verify(deque_program([], body), b"", None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    binary, _ = build_native(parser.parse_args().output)
    controls(binary)
    controls(binary.with_name("midstate-cached-bench"))
    print("MIDSTATE and FINAL passed SHA-256 boundary, routine and invalid-input controls.")
