"""Unsigned-window P-521 Schnorr spend using the stock Mersenne field compiler."""

from dataclasses import dataclass

import p521 as curve
from finney_mul import _be_word, _constant, _sub
from finney_register import Table, _encode_point, _negative, _opening, _point, _verify_literal
from p521 import WIDTH
from p521_stock import chord_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, emit, static_repeat, zeros
from register_vm import Op, PolicyOp, policy_const, policy_op
from signed_windows import _shifted_points, _slope


@dataclass(frozen=True)
class Window:
    base: tuple
    bits: int
    root: bytes

    def table(self):
        return _table(self.base, self.bits)


def _table(base, bits):
    points = [base]
    for _ in range(bits):
        shift = points[-1]
        points.extend(_shifted_points(points[:-1], shift, curve.P))
        points.append(curve.add(shift, shift))
    return Table([_encode_point(point, WIDTH) for point in points], bits)


class PublicTables:
    bits = 16

    def __init__(self, public):
        key = curve.lift_x(int.from_bytes(public, "big"))
        if key is None or len(public) != WIDTH:
            raise ValueError("expected a P-521 public key for 16-bit windows")
        self.public = public
        self.windows = []
        count, top = divmod(curve.N.bit_length(), self.bits)
        widths = [self.bits] * count + [top]
        bias = None
        for base in (curve.G, _negative(key, curve.P)):
            for width in widths:
                table = _table(base, width)
                self.windows.append(Window(base, width, table.root))
                bias = curve.add(bias, base)
                base = _point(table.entries[-1], WIDTH)
        entries = []
        start = curve.G
        # Two offsets per equal-x addition plus one infinite correction fit in 256.
        for _ in range(256):
            end = _negative(curve.add(start, bias), curve.P)
            entries.append(_encode_point(start, WIDTH) + _encode_point(end, WIDTH) if end is not None else b"")
            start = curve.add(start, curve.G)
        self.offsets = Table(entries, 8)


def _scalar_range():
    """Verify s<n by propagating one borrow across radix-2^32 digits."""
    return b"".join((
        policy_const(8, curve.encoded(curve.N)),
        _be_word(9, 1, 0, 2), _be_word(10, 8, 0, 2), _sub(9, 9, 10), policy_op(PolicyOp.TOALT, 0, 9),
        static_repeat(16, _be_word(9, 1, 2, 4, indexed=True), _be_word(10, 8, 2, 4, indexed=True),
                      _sub(9, 9, 10), policy_op(PolicyOp.TOALT, 0, 9)),
        _constant(10, 0), static_repeat(17, policy_op(PolicyOp.FROMALT, 9), _sub(9, 9, 10),
                                        policy_op(PolicyOp.LT, 10, 9, zeros(0))),
        policy_op(PolicyOp.VERIFY, 0, 10),
    ))


def program(tables):
    # Challenge/scalar are both BE66. Their top 9 bits occupy the first two bytes.
    code = [emit(Op.READ, 0, WIDTH), emit(Op.READ, 1, WIDTH), _scalar_range(),
            policy_op(PolicyOp.TOALT, 0, 0), policy_op(PolicyOp.TOALT, 0, 1),
            curve.challenge_program(tables.public), policy_op(PolicyOp.TOALT, 0, 0),
            emit(Op.READ, 6, 1), _opening(tables.offsets.root, 8, (0, 1, 2, 3), WIDTH),
            policy_op(PolicyOp.FROMALT, 7), policy_op(PolicyOp.FROMALT, 8),
            policy_op(PolicyOp.TOALT, 0, 2), policy_op(PolicyOp.TOALT, 0, 3)]
    for scalar in (7, 8):
        code.append(static_repeat(33, emit(Op.SLICE, 9, BYTE_UNITS | INDEX_BY_ITERATION | scalar, 0, 2, 2),
                                  policy_op(PolicyOp.TOALT, 0, 9)))
    chord = chord_program()
    for window in tables.windows:
        code.extend((policy_op(PolicyOp.FROMALT, 6), _opening(window.root, window.bits, (2, 3), WIDTH),
                     emit(Op.READ, 4, WIDTH), emit(Op.READ, 5, WIDTH), chord,
                     policy_op(PolicyOp.MOVE, 0, 4), policy_op(PolicyOp.MOVE, 1, 5)))
    code.extend((policy_op(PolicyOp.FROMALT, 3), policy_op(PolicyOp.FROMALT, 2),
                 policy_op(PolicyOp.FROMALT, 4), emit(Op.READ, 5, WIDTH), chord,
                 emit(Op.SLICE, 6, BYTE_UNITS | 5, WIDTH - 1, 1, 1),
                 emit(Op.SLICE, 6, 6, 7, 1, 1), _verify_literal(6, b"\0")))
    return b"".join(code)


def witness_stream(tables, message, signature):
    rx, s = signature[:WIDTH], signature[WIDTH:]
    challenge = curve.tagged_hash(b"challenge", rx + tables.public + message)
    digits = [int.from_bytes(scalar[i:i + 2], "big") for scalar in (s, challenge)
              for i in reversed(range(0, WIDTH, 2))]
    points, opened = [], []
    for window, digit in zip(tables.windows, digits, strict=True):
        table = window.table()
        points.append(_point(table.entries[digit], WIDTH))
        opened.append(table.opening(digit))
    for index, entry in enumerate(tables.offsets.entries):
        if not entry:
            continue
        current, correction = _point(entry[:2 * WIDTH], WIDTH), _point(entry[2 * WIDTH:], WIDTH)
        args = [signature, bytes([index]), tables.offsets.opening(index)]
        for point, opening in zip(points, opened, strict=True):
            if current[0] == point[0]:
                break
            next_point = curve.add(current, point)
            args.extend((opening, _encode_point(next_point, WIDTH), _slope(current, point, curve)))
            current = next_point
        else:
            if current[0] == correction[0]:
                continue
            result = curve.add(current, correction)
            if curve.encoded(result[0]) != rx or result[1] & 1:
                raise ValueError("signature does not satisfy P-521 equation")
            args.extend((curve.encoded(result[1]), _slope(current, correction, curve)))
            return b"".join(args)
    raise ValueError("no nonexceptional P-521 trace")
