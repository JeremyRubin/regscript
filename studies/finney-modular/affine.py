"""Fixed-base Finney-384 combs with script-committed points and affine slope hints."""

import finney384 as curve
from comb_tables import packed_tables, point_tables
from finney_register import _byte_slice, _verify_literal, challenge_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, ITERATION, byte, emit, static_repeat, zeros
from register_vm import Op, PolicyOp, STACK_DEST, policy_const, policy_if, policy_op, stack_items
from script_vm import encode_script_num


def _sub(dst, left, right):
    return policy_op(0x21, dst, left, right, 14)


def _mul(dst, left, right):
    return policy_op(0x22, dst, left, right, 14)


def _move(dst, src):
    return policy_op(PolicyOp.MOVE, dst, src)


def _eq(dst, left, right):
    return policy_op(PolicyOp.EQUAL, dst, left, right)


def _add(dst, left, right):
    return policy_op(PolicyOp.ADD, dst, left, right)


def _point_step():
    """Add (r2,r3) into (r0,r1). Empty x encodes the point at infinity."""
    # For equal finite x, y2 == -y1 gives infinity, including y1=y2=0.
    # Otherwise the only two equal-x points on this curve are identical.
    tangent = b"".join((
        _sub(7, 10, 1), _eq(9, 3, 7),
        policy_if(9, _move(0, zeros(0)) + _move(1, zeros(0)) + _move(11, zeros(0)),
                  _sub(7, 1, 7) + _mul(8, 0, 0) + _sub(9, 10, 8)
                  + _sub(8, 8, 9) + _sub(8, 8, 9)),
    ))
    chord = _sub(7, 2, 0) + _sub(8, 3, 1)
    # r7 is a nonzero denominator; r8 is the numerator. Authenticate the
    # supplied slope before using it to compute both output coordinates.
    finish = b"".join((
        emit(Op.READ, 6, curve.WIDTH), _mul(7, 6, 7), emit(Op.VERIFY_EQUAL, 7, 8),
        _mul(7, 6, 6), _sub(7, 7, 0), _sub(7, 7, 2),
        _sub(8, 0, 7), _mul(8, 6, 8), _sub(1, 8, 1), _move(0, 7),
    ))
    finite_pair = (_move(11, byte(1)) + _eq(9, 0, 2) + policy_if(9, tangent, chord)
                   + policy_if(11, finish))
    return (_eq(9, 2, zeros(0)) + policy_if(9, b"", _eq(9, 0, zeros(0)) +
            policy_if(9, _move(0, 2) + _move(1, 3), finite_pair)))


def _rounds(teeth):
    if not 2 <= teeth <= 8:
        raise ValueError("comb needs 2 through 8 teeth")
    return 8 * ((curve.WIDTH + teeth - 1) // teeth)


def _digits(dst, src, teeth, rounds):
    """Transpose MSB-first scalar bits into one raw lookup index per round."""
    octets = rounds // 8
    pad = teeth * octets - curve.WIDTH
    preamble = emit(Op.JOIN, src, 2, zeros(pad), src) if pad else b""
    stripes = b"".join(emit(Op.SLICE, 4 + i, BYTE_UNITS | INDEX_BY_ITERATION | src,
                            i * octets, 1, 1) for i in range(teeth))
    digit = bytearray(_move(2, zeros(1)))
    for i in range(teeth):
        digit.extend(emit(Op.SLICE, 3, INDEX_BY_ITERATION | (4 + i), 0, 1, 1))
        digit.extend(emit(Op.JOIN_BITS, 2, 2, 3, 1, 1))
    digit.extend(_move(STACK_DEST, 2))
    return (preamble + static_repeat(octets, stripes, static_repeat(8, bytes(digit)),
                                   emit(Op.JOIN, STACK_DEST, 1, stack_items(8)))
            + emit(Op.JOIN, dst, 1, stack_items(octets)))


def program(public_key, teeth=8):
    rounds = _rounds(teeth)
    slots = packed_tables(point_tables(public_key, teeth, rounds))

    # Two scalar-specific tables share the stack. Add 2^teeth to the
    # second table's index. A zero sign byte allows every unsigned index.
    lookup = (emit(Op.SLICE, 9, BYTE_UNITS | INDEX_BY_ITERATION | 12, 0, 1, 1)
              + emit(Op.JOIN, 9, 2, 9, zeros(1)) + policy_op(PolicyOp.PEEK, 4, 9)
              + emit(Op.SLICE, 9, BYTE_UNITS | INDEX_BY_ITERATION | 13, 0, 1, 1))
    if teeth == 8:
        lookup += emit(Op.JOIN, 9, 2, 9, byte(1))
    else:
        lookup += (emit(Op.JOIN, 9, 2, 9, zeros(1))
                   + policy_const(8, encode_script_num(1 << teeth)) + _add(9, 9, 8))
    lookup += policy_op(PolicyOp.PEEK, 5, 9)

    # The first group operation doubles the accumulator. The next two add
    # the selected scalar multiples of G and -P, respectively.
    addend = (policy_op(PolicyOp.NUMEQUAL, 9, ITERATION, byte(1))
              + policy_if(9, _move(7, 4), _move(7, 5)) + _eq(9, 7, zeros(0))
              + policy_if(9, _move(2, zeros(0)) + _move(3, zeros(0)),
                          _byte_slice(2, 7, 0, curve.WIDTH) + _byte_slice(3, 7, curve.WIDTH, curve.WIDTH)))
    three_steps = static_repeat(3, policy_op(PolicyOp.NUMEQUAL, 9, ITERATION, byte(0)),
                                policy_if(9, _move(2, 0) + _move(3, 1), addend), _point_step())
    pop = policy_op(PolicyOp.TAKE, 9, byte(0))
    return b"".join((
        emit(Op.READ, 0, curve.WIDTH), emit(Op.READ, 12, curve.WIDTH),
        policy_const(14, curve.encoded(curve.N)), _sub(7, 12, 12),
        policy_op(PolicyOp.TOALT, 0, 0), challenge_program(public_key),
        _digits(12, 12, teeth, rounds), _digits(13, 0, teeth, rounds), slots,
        _move(0, zeros(0)), _move(1, zeros(0)), policy_const(10, bytes(curve.WIDTH)),
        policy_const(14, curve.encoded(curve.P)), static_repeat(rounds, lookup, three_steps),
        static_repeat(4, static_repeat(1 << (teeth - 1), pop)),
        policy_op(PolicyOp.FROMALT, 9), emit(Op.VERIFY_EQUAL, 0, 9),
        _byte_slice(6, 1, curve.WIDTH - 1, 1), emit(Op.SLICE, 6, 6, 7, 1, 1),
        _verify_literal(6, b"\0"),
    ))


def _slope(left, right):
    """Return the unique slope exactly when the group step consumes one."""
    if left is None or right is None:
        return b""
    x, y = left
    u, v = right
    if x != u:
        return curve.encoded((v - y) * pow((u - x) % curve.P, -1, curve.P) % curve.P)
    if (y + v) % curve.P == 0:
        return b""
    return curve.encoded((3 * x * x) * pow(2 * y, -1, curve.P) % curve.P)


def witness_stream(public_key, message, signature, teeth=8):
    if len(signature) != 2 * curve.WIDTH:
        raise ValueError("incorrect Finney-384 signature size")
    rounds = _rounds(teeth)
    tables = point_tables(public_key, teeth, rounds)
    rx, s = signature[:curve.WIDTH], int.from_bytes(signature[curve.WIDTH:], "big")
    e = int.from_bytes(curve.tagged_hash(b"challenge", rx + public_key + message), "big")
    acc = None
    parts = [signature]
    for bit in reversed(range(rounds)):
        parts.append(_slope(acc, acc))
        acc = curve.add(acc, acc)
        for scalar, table in zip((s, e), tables, strict=True):
            digit = sum(((scalar >> (bit + i * rounds)) & 1) << i for i in range(teeth))
            parts.append(_slope(acc, table[digit]))
            acc = curve.add(acc, table[digit])
    if acc is None or curve.encoded(acc[0]) != rx or acc[1] & 1 or s >= curve.N:
        raise ValueError("incorrect Finney-384 signature")
    return b"".join(parts)
