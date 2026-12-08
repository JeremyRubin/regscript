"""Short-Weierstrass comb verifier for the experimental modular instructions."""

import finney384
from comb_tables import packed_tables, point_tables
from finney_register import challenge_program
from register_fips205 import BYTE_UNITS, byte, emit, static_repeat, zeros
from register_vm import STACK_DEST, Op, PolicyOp, policy_const, policy_if, policy_op
from script_vm import encode_script_num


ZERO, ONE, MODULUS = 12, 13, 14


def _sub(dst, a, b):
    return policy_op(0x21, dst, a, b, MODULUS)


def _mul(dst, a, b):
    return policy_op(0x22, dst, a, b, MODULUS)


def _move(dst, a):
    return policy_op(PolicyOp.MOVE, dst, a)


def _twice(dst, a):
    return _sub(11, ZERO, a) + _sub(dst, a, 11)


def _double(coefficient=0):
    """Double (X,Y,Z) in r0,r1,r2 for curve coefficient a=0 or a=-3."""
    x, y, z = 0, 1, 2
    a, b, c, s, m = 5, 6, 7, 8, 9
    # The tangent numerator is 3X²+aZ⁴. For a=-3 factor X²-Z⁴
    # into (X-Z²)(X+Z²) while all three original coordinates are live.
    if coefficient == 0:
        tangent_factor = _mul(a, x, x)
    elif coefficient == -3:
        tangent_factor = (_mul(a, z, z) + _sub(11, ZERO, a) + _sub(m, x, a)
                          + _sub(a, x, 11) + _mul(a, m, a))
    else:
        raise ValueError("doubling requires a=0 or a=-3")
    return b"".join((
        tangent_factor, _mul(b, y, y), _mul(c, b, b),
        _mul(s, x, b), _twice(s, s), _twice(s, s),       # S=4XY²
        _sub(11, ZERO, a), _sub(m, a, 11), _sub(m, m, 11),  # M=3 times the tangent factor
        _mul(z, y, z), _twice(z, z),
        _mul(x, m, m), _sub(x, x, s), _sub(x, x, s),
        _sub(y, s, x), _mul(y, y, m),
        _twice(c, c), _twice(c, c), _twice(c, c), _sub(y, y, c),
    ))


def _eq(dst, a, b):
    return policy_op(PolicyOp.EQUAL, dst, a, b)


def _mixed_add(coefficient=0):
    """Add a finite affine (r3,r4) to the possibly infinite accumulator."""
    x, y, z, u, v = range(5)
    h, r, hh, hhh, t, flag = range(5, 11)
    ordinary = b"".join((
        _mul(hh, h, h), _mul(hhh, h, hh), _mul(t, x, hh), _mul(z, z, h),
        _mul(x, r, r), _sub(x, x, hhh), _sub(x, x, t), _sub(x, x, t),
        _sub(t, t, x), _mul(t, r, t), _mul(y, y, hhh), _sub(y, t, y),
    ))
    exceptional = _eq(flag, r, ZERO) + policy_if(flag, _double(coefficient), _move(z, ZERO))
    both = b"".join((
        _mul(t, z, z), _mul(h, u, t), _mul(t, t, z), _mul(r, v, t),
        _sub(h, h, x), _sub(r, r, y), _eq(flag, h, ZERO),
        policy_if(flag, exceptional, ordinary),
    ))
    return _eq(flag, z, ZERO) + policy_if(
        flag, _move(x, u) + _move(y, v) + _move(z, ONE), both,
    )


def _repeat(times, block):
    chunks = []
    while times > 255:
        chunks.append(static_repeat(255, block))
        times -= 255
    if times:
        chunks.append(block if times == 1 else static_repeat(times, block))
    return b"".join(chunks)


def _inverse_z(modulus):
    """Return Z^(p-2) in r7. Compress the long leading run of one bits."""
    acc, saved, z = 7, 8, 2
    square = _mul(acc, acc, acc)
    exponent = bin(modulus - 2)[2:]
    prefix = exponent.index("0")

    def leading_ones(count):
        if count == 1:
            return _move(acc, z)
        if count % 2:
            return leading_ones(count - 1) + square + _mul(acc, acc, z)
        half = count // 2
        return leading_ones(half) + _move(saved, acc) + _repeat(half, square) + _mul(acc, acc, saved)

    tail = [square + (_mul(acc, acc, z) if bit == "1" else b"") for bit in exponent[prefix:]]
    return leading_ones(prefix) + b"".join(tail)


def _comb_digits(width, rounds, scalar_bits):
    """Push both table indices for each row, with the highest row on top."""
    # SLICE encodes its offset in one byte. Chunks of 24 bytes keep the
    # per-bit offsets encodable, including for a 66-byte P-521 scalar.
    size = (scalar_bits + 7) // 8
    chunks = (size + 23) // 24
    response, challenge = 8 - 2 * chunks, 8 - chunks
    parts = [policy_const(10, encode_script_num(1 << width))]
    for scalar, first in ((1, response), (0, challenge)):
        for i in range(chunks):
            length = min(24, size - 24 * i)
            parts.append(emit(Op.SLICE, first + i, BYTE_UNITS | scalar, 24 * i, length, length))
    for row in range(rounds):
        for first in (challenge, response):
            parts.append(_move(8, zeros(0)))
            for column in reversed(range(width)):
                bit = row + column * rounds
                if bit >= scalar_bits:
                    continue
                offset = 8 * size - 1 - bit
                parts.append(emit(Op.SLICE, 9, first + offset // 192, offset % 192, 1, 1))
                parts.append(emit(Op.JOIN_BITS, 8, 8, 9, 1, 1))
            parts.append(emit(Op.JOIN, 8, 2, 8, zeros(1)))
            if first == challenge:
                parts.append(policy_op(PolicyOp.ADD, 8, 8, 10))
            parts.append(policy_op(PolicyOp.TOALT, 0, 8))
    return b"".join(parts)


def _add_entry(size, coefficient):
    # Table entries are either empty (infinity) or x||y.
    return b"".join((
        policy_op(PolicyOp.FROMALT, 8), policy_op(PolicyOp.PEEK, 9, 8), _eq(10, 9, zeros(0)),
        policy_if(10, b"", emit(Op.SLICE, 3, BYTE_UNITS | 9, 0, size, size)
                  + emit(Op.SLICE, 4, BYTE_UNITS | 9, size, size, size) + _mixed_add(coefficient)),
    ))


def _mersenne_nonce_y(curve):
    """Lift r to its even y. For p=2^k-1 the square-root exponent is 2^(k-2)."""
    if curve.A != -3 or curve.P & (curve.P + 1):
        raise ValueError("expected a=-3 and a Mersenne prime")
    return b"".join((
        # (r²-3)r+b, with r in r9. Negating the constant expresses addition.
        _mul(8, 9, 9), policy_const(6, curve.encoded(3)), _sub(8, 8, 6), _mul(8, 8, 9),
        policy_const(6, curve.encoded((-curve.B) % curve.P)), _sub(8, 8, 6),
        _repeat(curve.P.bit_length() - 2, _mul(8, 8, 8)),
        emit(Op.SLICE, 10, BYTE_UNITS | 8, curve.WIDTH - 1, 1, 1),
        emit(Op.SLICE, 10, 10, 7, 1, 1), _eq(10, 10, byte(1)),
        policy_if(10, _sub(8, ZERO, 8)),
    ))


def program(public, width=8, *, supply_y=False, curve=finney384, challenge_script=challenge_program,
            mersenne_lift=False):
    """Compile direct scalar multiplication, optionally reading the affine nonce y."""
    if not 1 <= width <= 8:
        raise ValueError("comb width outside 1..8")
    scalar_bits = curve.N.bit_length()
    rounds = (scalar_bits + width - 1) // width
    if 2 * rounds + (2 << width) + 1 > 1000:
        raise ValueError("comb indices and embedded tables exceed the stack limit")
    size, encode = curve.WIDTH, curve.encoded
    # SUBMOD on s under N enforces its canonical range before scalar arithmetic.
    chunks = [
        policy_const(ZERO, encode(0)), policy_const(ONE, encode(1)),
        policy_const(MODULUS, encode(curve.N)), emit(Op.READ, 0, size),
        policy_op(PolicyOp.TOALT, 0, 0), emit(Op.READ, 1, size), _sub(1, 1, ZERO),
        policy_op(PolicyOp.TOALT, 0, 1), challenge_script(public),
        policy_op(PolicyOp.FROMALT, 1), packed_tables(point_tables(public, width, rounds, curve), encode),
        _comb_digits(width, rounds, scalar_bits), policy_const(MODULUS, encode(curve.P)),
        _move(0, ZERO), _move(1, ZERO), _move(2, ZERO),
    ]
    # The combined body exceeds the 255-byte REPEAT encoding limit.
    entry = _add_entry(size, curve.A)
    chunks.append((entry * 2) + (_double(curve.A) + entry * 2) * (rounds - 1))
    # Affine equality X=rZ² also enforces canonical r; Z=0 is always invalid.
    chunks.extend((
        policy_op(PolicyOp.FROMALT, 9), _eq(10, 2, ZERO), policy_op(PolicyOp.NOT, 10, 10),
        policy_op(PolicyOp.VERIFY, 0, 10), _mul(6, 2, 2), _mul(6, 6, 9),
        emit(Op.VERIFY_EQUAL, 0, 6),
    ))
    if supply_y or mersenne_lift:
        if supply_y and mersenne_lift:
            raise ValueError("choose one source for the affine nonce y")
        # X=rZ², Y=yZ³, Z!=0 and curve membership bind this field value.
        chunks.append(emit(Op.READ, 8, size) if supply_y else _mersenne_nonce_y(curve))
        chunks.extend((_mul(6, 2, 2), _mul(6, 6, 2),
                       _mul(6, 8, 6), emit(Op.VERIFY_EQUAL, 1, 6)))
    else:
        chunks.extend((_inverse_z(curve.P), _mul(8, 7, 7), _mul(8, 8, 7), _mul(8, 8, 1)))
    chunks.extend((
        emit(Op.SLICE, 9, BYTE_UNITS | 8, size - 1, 1, 1),
        emit(Op.SLICE, 9, 9, 7, 1, 1), emit(Op.VERIFY_EQUAL, 9, byte(0)),
        _repeat(2 << width, policy_op(PolicyOp.TAKE, 9, byte(0))),
    ))
    return b"".join(chunks)


def witness_stream(signature, *, supply_y=False, curve=finney384):
    """Canonical direct-verifier wire arguments for a valid signature."""
    if len(signature) != 2 * curve.WIDTH:
        raise ValueError("invalid signature length")
    if supply_y:
        point = curve.lift_x(int.from_bytes(signature[:curve.WIDTH], "big"))
        if point is None:
            raise ValueError("invalid nonce x")
        return signature + curve.encoded(point[1])
    return signature
