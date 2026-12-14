"""Control vectors for the study-only bounded FROM..END loop on routine leaves."""
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from shutil import copy
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import sys

from hash_routines_native import ROOT, build_bench, stage


ORDINAL = 0x30


@cache
def range_vm():
    """Load the reference VM with one study-only extension in temporary storage."""
    sys.path.insert(0, str(ROOT / "demo"))
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "register_vm.py"
        copy(ROOT / "demo" / source.name, source)
        with Path(__file__).with_name("hash_routines_range_python.patch").open("rb") as patch:
            run(["patch", "-s", "-p1"], cwd=tmp, stdin=patch, check=True)
        spec = spec_from_file_location("regscript_range_reference", source)
        module = module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        return module


def for_range(start_selector, exclusive_end, body):
    """The active ordinal is the actual loop index, including its starting offset."""
    return bytes((0x51, start_selector, exclusive_end, len(body))) + body


def check_range(binary):
    vm = range_vm()
    from fips205_spend import make_p2mr_transaction
    # Each check reads a witness byte and compares it to the active ordinal.
    check = bytes.fromhex("01 01 c1 30")
    bounded = for_range(0x12, 5, check)
    sibling = for_range(ORDINAL, 3, check) + check
    nested = bytes((0x50, 1, len(sibling))) + sibling
    empty = for_range(0x15, 5, check)
    numeric = bytes.fromhex("b0 2a") + for_range(0, 5, check)

    def verify(body, data, *, work=None, schedule=b"\x02"):
        # All control vectors use a single definition with no arguments or returns.
        program = bytes((1, 0, 0, len(body))) + body + schedule
        physical = 5 + len(data) + len(program)
        remaining = 0 if work is None else 656 + 4 * physical - work
        fixture = "\n".join((program.hex(), data.hex(), "f7", "", "00" * 32, "2", "0",
                             "4294967295", "reject" if work is None else "normal",
                             str(remaining), "")).encode()
        check_output([str(binary), "1"], input=fixture)
        tx = make_p2mr_transaction(program, leaf_version=vm.ROUTINE_LEAF_VERSION, sibling_hash=None)
        try:
            result = vm.execute_register(program, [data], tx.control_block, sighash_context=tx.context)
        except vm.ScriptFailure:
            if work is not None:
                raise
        else:
            if work is None or result.budget_remaining != remaining:
                raise ValueError("reference range outcome or work differs from the fixture")

    verify(bounded, bytes((2, 3, 4)), work=13)
    verify(empty, b"", work=4)
    verify(numeric, bytes.fromhex("03000000 03 04"), work=12)
    upper_bound = bytes.fromhex("b0 2a") + for_range(0, 255, check)
    verify(upper_bound, bytes.fromhex("fe000000 fe"), work=9)
    verify(upper_bound, bytes.fromhex("ff000000"), work=6)
    verify(nested, bytes((0, 1, 2, 0, 1, 2, 1)), work=30)
    verify(nested, bytes((0, 1, 2, 2, 1, 2, 1)))
    verify(for_range(0x16, 5, check), b"")
    verify(for_range(0x15, 5, b"\xff"), b"")
    verify(empty, b"\x01")
    verify(numeric, bytes.fromhex("00010000"))
    verify(bytes.fromhex("b0 15 13") + for_range(0, 5, check), b"")
    deep = check
    for _ in range(4):
        deep = for_range(0x15, 5, deep)
    # The schedule's depth and the body's maximum compose even on a zero-trip path.
    verify(deep, b"", schedule=bytes((0, 1, 2)))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check_range(build_bench(stage(Path(tmp) / "interpreter", range_loop=True)))
    print("The native and reference range trials matched ordinal, empty-range, width, nesting and malformed controls.")
