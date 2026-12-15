"""Check the experimental committed contribution header and its signed presentations."""
from argparse import ArgumentParser
from contextlib import closing
from ctypes import byref
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from bench import normalized_cost
from conformance import Authenticate, Differential, Host, Result, Sighash, Span, Verifier
from curves.run import inputs, make_spend
from fips205_spend import make_p2mr_transaction
from hash_corpus import reservation
from program_header import decode_header, encode_header, transaction_reservation
from register_deque import deque_program, uint
from register_vm import DEQUE_LEAF_VERSION, policy_const
from script_vm import witness_size

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from studies.stark.ladder import parse, wire


def expect_value_error(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError(f"{function.__name__} accepted {args!r}")


def native_receipt(vm, program, stream, tx):
    host = Host(tx.context)
    services = Verifier(None, tx.context.version, tx.context.lock_time,
                        int.from_bytes(tx.context.input_sequence, "little"),
                        host.callback(Authenticate, host.authenticate),
                        host.callback(Sighash, host.sighash), vm.digest, vm.chain, vm.domain, vm.schnorr)
    items = (Span * 3)(*map(Span.of, (stream, program, tx.control_block)))
    result = Result()
    accepted = vm.verify(services, items, byref(result))
    if host.error:
        raise host.error
    return result if accepted else None


def check_framing(header_vm):
    plain = deque_program([], b"")
    assert plain == b"\x00\x00"
    assert encode_header(plain, None) == plain
    assert decode_header(plain) is None
    for value, field in ((0, b"\x00"), (127, b"\x7f"), (128, b"\x80\x01"),
                         (2000, b"\xd0\x0f"), (4_000_000, b"\x80\x92\xf4\x01")):
        program = encode_header(plain, value)
        assert program == b"\x80" + field + b"\x00"
        assert decode_header(program) == value
        assert reservation(header_vm.lib, program) == (0, 0)
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
        assert native_receipt(header_vm, program, b"", tx) is not None
    full = deque_program([(1, 1)] * 64, b"")
    assert full[0] == 64
    assert encode_header(full, 1) == b"\xc0\x01" + full[1:]
    assert decode_header(encode_header(full, 1)) == 1
    assert normalized_cost(header_vm.lib, encode_header(full, 1)) == 0

    expect_value_error(encode_header, plain, -1)
    expect_value_error(encode_header, plain, 4_000_001)
    # A success marker in main never bypasses a malformed program header.
    tail = b"\x00\xf0"
    malformed = (b"", b"\x80", b"\x80\x80", b"\x41" + tail, b"\xc1\x01" + tail,
                 b"\x80\x80\x00" + tail, b"\x80" + uint(4_000_001) + tail)
    for program in malformed:
        expect_value_error(decode_header, program)
        expect_value_error(normalized_cost, header_vm.lib, program)
        expect_value_error(reservation, header_vm.lib, program)
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
        assert native_receipt(header_vm, program, b"", tx) is None


def check_pool():
    plain = deque_program([], b"")
    zero = encode_header(plain, 0)
    high = encode_header(plain, 2000)
    assert transaction_reservation([(100, None)]) == 0
    assert transaction_reservation([(100, plain)]) == 264
    assert transaction_reservation([(100, zero)]) == 0
    # The same non-RegScript input contributes physical funding whichever
    # sibling supplies the explicit header and independent of input order.
    mixed = [(120, None), (150, high), (100, plain), (130, zero)]
    assert transaction_reservation(mixed) == 284 + 2000 + 264
    assert transaction_reservation(reversed(mixed)) == 284 + 2000 + 264
    expect_value_error(transaction_reservation, [(100, encode_header(plain, 4_000_000)), (0, None)])


def check_signed_transport(baseline, header_vm):
    curve, public, main, _, secret = inputs("named-secp256k1")
    # A constant makes the ForHALF presentation physically smaller on this fixture.
    plain = deque_program([], policy_const(9, bytes(256)) + main)
    explicit = encode_header(plain, 2000)
    changed = encode_header(plain, 2001)
    signed = {}
    for program in (plain, explicit, changed):
        tx, _, sig, _ = make_spend(curve, public, program, None, secret=secret, leaf_version=DEQUE_LEAF_VERSION)
        signed[program] = tx, sig
    reference = native_receipt(baseline, plain, signed[plain][1], signed[plain][0])
    assert reference is not None
    assert native_receipt(baseline, explicit, signed[explicit][1], signed[explicit][0]) is None
    assert native_receipt(header_vm, changed, signed[explicit][1], signed[explicit][0]) is None
    assert native_receipt(header_vm, changed, signed[explicit][1], signed[changed][0]) is None
    assert native_receipt(header_vm, changed, signed[changed][1], signed[changed][0]) is not None
    assert normalized_cost(header_vm.lib, plain) == normalized_cost(header_vm.lib, explicit)
    assert reservation(header_vm.lib, plain) == reservation(header_vm.lib, explicit)

    with TemporaryDirectory() as directory:
        parser = parse.build_parser(directory)
        for program, amount in ((plain, None), (explicit, 2000)):
            tx, sig = signed[program]
            encoded = parse.encode(program, parser)
            decoded = wire.decode(encoded)
            assert decoded == program
            measured = native_receipt(header_vm, decoded, sig, tx)
            assert measured is not None
            assert (measured.spent, measured.dispatches) == (reference.spent, reference.dispatches)
            raw_size = witness_size([sig, program, tx.control_block])
            # Include the study transport's one-byte tag in physical weight.
            compressed_size = witness_size([sig, bytes(1) + encoded, tx.control_block])
            assert compressed_size < raw_size
            for size in (raw_size, compressed_size):
                assert transaction_reservation([(size, decoded)]) == (164 + size if amount is None else amount)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library_dir", type=Path, nargs="?", default=ROOT / "build/normalized-ops")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    with (closing(Differential(args.library_dir / "baseline.so", True, True)) as baseline,
          closing(Differential(args.library_dir / "header.so", True, True)) as header_vm):
        check_framing(header_vm)
        check_pool()
        check_signed_transport(baseline, header_vm)
    print("Verified program headers, pooled contributions, signed leaves and ForHALF presentations.")
