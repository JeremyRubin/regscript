"""Register Script for finite, nonvertical affine chords on Finney-384."""

import finney_mul as mul
from finney384 import P, WIDTH
from register_fips205 import BYTE_UNITS, emit, zeros
from register_policy import PolicyOp
from register_vm import Op, STACK_DEST, policy_const, policy_if, policy_op, stack_items
from script_vm import encode_script_num


FIELD_BYTES = P.to_bytes(WIDTH, "big")


def _slice(dst, src, offset, length):
    return emit(Op.SLICE, dst, BYTE_UNITS | src, offset, length, length)


def _unsigned_word(dst, src, offset, width):
    """Convert a fixed 1..3-byte big-endian field limb to a positive ScriptNum."""
    return b"".join(
        [_slice(STACK_DEST, src, i, 1) for i in reversed(range(offset, offset + width))]
        + [emit(Op.JOIN, dst, 2, stack_items(width), zeros(1))]
    )


def _canonical(src):
    # All values with one of the high 352 bits clear are less than p.
    high, limit, equal, valid = 8, 9, 10, 11
    check_low = b"".join((
        _unsigned_word(high, src, 44, 2),
        policy_const(limit, encode_script_num(int.from_bytes(FIELD_BYTES[44:46], "big"))),
        policy_op(PolicyOp.NUMEQUAL, equal, high, limit),
        policy_if(equal, b"".join((
            _unsigned_word(high, src, 46, 2),
            policy_const(limit, encode_script_num(int.from_bytes(FIELD_BYTES[46:48], "big"))),
        ))),
        policy_op(PolicyOp.LT, valid, high, limit),
        policy_op(PolicyOp.VERIFY, 0, valid),
    ))
    return b"".join((
        _slice(high, src, 0, 44),
        policy_const(limit, FIELD_BYTES[:44]),
        policy_op(PolicyOp.EQUAL, equal, high, limit),
        policy_if(equal, check_low),
    ))


def chord_program():
    """Check P1 + P2 = P3. Registers r0..r5 contain the six 48-byte coordinates.

    The caller establishes curve membership and canonical coordinates for P1
    and P2. The chord equations establish membership for the canonical P3.
    The verifier rejects equal input x coordinates. It preserves r0..r5 and
    both stacks, including any preexisting entries.
    """
    return b"".join((
        _canonical(4), _canonical(5),
        policy_op(PolicyOp.EQUAL, 8, 0, 2),
        policy_op(PolicyOp.NOT, 8, 8),
        policy_op(PolicyOp.VERIFY, 0, 8),
        emit(Op.READ, 6, WIDTH),
        _canonical(6), mul.slope_limbs(),
        mul.mul_relation_program((2, 0), [(1, 3), (-1, 1)]),
        mul.mul_relation_program(None, [(1, 0), (1, 2), (1, 4)]),
        mul.mul_relation_program((0, 4), [(1, 1), (1, 5)]),
        mul.drop_limbs(),
    ))


def chord_witness(left, right, result):
    """Supply the slope and the exact quotients for the three field equations."""
    x1, y1 = left
    x2, y2 = right
    x3, y3 = result
    dx = (x2 - x1) % P
    slope = (y2 - y1) * pow(dx, -1, P) % P
    return b"".join((
        slope.to_bytes(WIDTH, "big"),
        mul.mul_relation_witness(slope, x2 - x1, [(1, y2), (-1, y1)]),
        mul.mul_relation_witness(slope, slope, [(1, x1), (1, x2), (1, x3)]),
        mul.mul_relation_witness(slope, x1 - x3, [(1, y1), (1, y3)]),
    ))
