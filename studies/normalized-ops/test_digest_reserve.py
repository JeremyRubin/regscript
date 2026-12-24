"""Check the single-pass digest reservation using hand-counted 0xda programs."""

import argparse
from ctypes import CDLL, POINTER, byref, c_bool, c_size_t, c_uint32, c_void_p
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "demo"))
from register_deque import CURSOR_UNIT, Cursor, bank_source, batch, call_routine, deque_program
from register_fips205 import emit, static_repeat
from register_vm import Op, PolicyOp, hash_widths, policy_arg, policy_const, policy_if, policy_op


def check(library):
    scan = CDLL(str(library.resolve())).study_hash_work
    scan.argtypes = [c_void_p, c_size_t, POINTER(c_uint32), POINTER(c_uint32)]
    scan.restype = c_bool

    def reservation(main, banks=(), routines=()):
        program = deque_program(banks, main, routines=routines)
        normalized, digest = c_uint32(), c_uint32()
        if not scan(program, len(program), byref(normalized), byref(digest)):
            return None
        return normalized.value, digest.value

    sha256 = emit(Op.HASH, 1, 32, 1, 0)
    hash256 = policy_op(PolicyOp.HASH256, 1, 0)
    for size, blocks in [(0, 1), (55, 1), (56, 2), (119, 2), (120, 3), (520, 9)]:
        data = policy_const(0, bytes(size))
        assert reservation(data + sha256) == (2, blocks), size
        assert reservation(data + hash256) == (2, blocks + 1), size

    # A double SHA-256 consumes one extra block and writes a 32-byte digest.
    compound = policy_const(0, bytes(520)) + hash256 + policy_op(PolicyOp.HASH256, 2, 1)
    assert reservation(compound) == (3, (9 + 1) + (1 + 1))
    assert reservation(policy_const(0, bytes(512)) + emit(Op.HASH, 1, 32, 2, 0, 0)) == (2, 17)

    # MUL also writes its separately encoded high destination. VERIFY's
    # nominal zero destination leaves r0 alone.
    prefix = policy_const(0, b"") + policy_const(1, bytes(50))
    multiply = policy_op(PolicyOp.MUL, 2, 0, 0x11, 0x11)
    assert reservation(prefix + multiply + emit(Op.HASH, 3, 32, 2, 0, 1)) == (4, 2)
    verify = policy_op(PolicyOp.VERIFY, 0, 0x11)
    assert reservation(policy_const(0, bytes(56)) + verify + sha256) == (3, 2)

    # Both fixed 55-byte slots and variable slots with a 55-byte maximum
    # fit one padded block. A variable slot's two metadata bytes aren't hashed.
    for width, blocks in [(55, 1), (520 + 55, 1), (56, 2), (520 + 56, 2)]:
        push = policy_const(15, bytes(55 if blocks == 1 else 56))
        assert reservation(push + emit(Op.HASH, 1, 32, 1, bank_source(0, 0)),
                           banks=[(width, 1)]) == (2, blocks)

    # Known witness read widths fix the CHAIN's preimage at 72 bytes.
    # PATH with a 30-byte prefix has two 64-byte nodes and one 48-byte leaf.
    widths = hash_widths(1, 16)
    read = emit(Op.READ, 0, 55) + emit(Op.READ, 1, 16)
    chain = emit(Op.CHAIN, 1, 1, 0x11, 4, widths, 1, 0)
    path = emit(Op.READ, 0, 30) + emit(Op.PATH, 1, 0, 0x10, 0x82, widths, 1)
    assert reservation(read + chain + path) == (11, 3 * 2 + 2 * 2 + 1)

    # The costly branch has fewer dispatches. Each counter takes its own max.
    simple = policy_const(0, b"") * 3
    guarded = policy_if(4, simple, policy_op(PolicyOp.HASH256, 2, 0x11))
    assert reservation(policy_arg(4) + guarded) == (5, 2)
    lengths = policy_if(4, policy_const(0, bytes(55)), policy_const(0, bytes(56)))
    assert reservation(policy_arg(4) + lengths + sha256) == (4, 2)

    # Routine bodies contribute only on invocation. Two BATCH records each
    # invoke once per visit. All five calls hash one short literal selector.
    body = policy_op(PolicyOp.HASH256, 2, 0x11)
    schedule = batch(2, [0], [(0, []), (0, [])])
    assert reservation(b"", routines=[body]) == (0, 0)
    assert reservation(call_routine(0) + schedule, routines=[body]) == (11, 10)
    assert reservation(static_repeat(3, body)) == (4, 6)

    # The input stays 55 bytes on both back edges. If either branch can
    # grow it to 56, the loop uses the general bound. The following hash
    # still knows that both paths wrote at most 56 bytes.
    nested = static_repeat(2, static_repeat(3, sha256))
    assert reservation(emit(Op.READ, 0, 55) + nested) == (10, 6)
    change = policy_if(4, emit(Op.READ, 0, 56), emit(Op.READ, 0, 55))
    guarded_loop = policy_arg(4) + emit(Op.READ, 0, 55) + static_repeat(2, sha256, change)
    assert reservation(guarded_loop + sha256) == (10, 2 * 9 + 2)

    # A single digest in either order uses both 32-byte arguments. Adding
    # a second digest forces the generic routine reservation on each visit.
    pair = policy_if(4, emit(Op.HASH, 2, 32, 2, 0, 1), emit(Op.HASH, 2, 32, 2, 1, 0))
    bank = [(32 + CURSOR_UNIT, 1)]
    with_args = policy_const(15, bytes(32)) + batch(2, [2], [(0, [bytes(32), Cursor(0)])])
    assert reservation(with_args, bank, [pair]) == (12, 2 * 2)
    second = emit(Op.HASH, 3, 32, 1, 2)
    assert reservation(with_args, bank, [pair + second]) == (14, 2 * (17 + 1))

    # Later loop visits and calls can enlarge a register. An estimate can
    # widen to the ISA maximum or track the new width more precisely.
    loop = static_repeat(2, sha256, emit(Op.READ, 0, 56))
    ops, digest = reservation(emit(Op.READ, 0, 1) + loop + hash256)
    assert ops == 7 and digest >= 1 + 2 + 3
    ops, digest = reservation(policy_const(0, b"") + call_routine(0) + sha256,
                              routines=[emit(Op.READ, 0, 56)])
    assert ops == 4 and digest >= 2

    success = bytes([int(Op.MAP) << 4])
    assert reservation(hash256 + policy_if(4, b"", success)) == (0, 0)
    assert reservation(b"", routines=[success]) is None
    for kind in (0x0c, 0x0d, 0x0f):
        raw = bytes([int(Op.POLICY) << 4, kind, 0])
        assert reservation(raw) is None
        assert reservation(policy_if(0x10, raw)) is None
        assert reservation(b"", routines=[raw]) is None
    assert reservation(emit(Op.READ, 0)) is None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", nargs="?", type=Path, default=ROOT / "build/normalized-ops/candidate.so")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    check(args.library)
    print("Digest reservation checks passed.")
