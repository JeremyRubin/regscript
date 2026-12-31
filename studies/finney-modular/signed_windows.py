"""Finney trial with signed radix windows and half-sized Merkle tables."""

from dataclasses import dataclass
from hashlib import sha256
from itertools import groupby

import finney384
from finney384 import WIDTH
from finney_register import (
    Table, _byte_slice, _encode_point, _negative, _opening, _point,
    _verify_literal, challenge_program,
)
from register_fips205 import INDEX_BY_ITERATION, emit, static_repeat, zeros
from register_vm import Op, PolicyOp, STACK_DEST, policy_const, policy_if, policy_op, stack_items

from windowed import _add_point, reconstructed_opening


MOD_SUB = 0x21


def _slope(left, right, curve=finney384):
    x, y = left
    u, v = right
    return curve.encoded((v - y) * pow((u - x) % curve.P, -1, curve.P) % curve.P)


def _shifted_points(points, shift, modulus=finney384.P):
    """Add a fixed finite point to points of distinct x from it, in one inversion."""
    x, y = shift
    product = 1
    prefixes = []
    for u, _ in points:
        prefixes.append(product)
        product = product * (x - u) % modulus
    reciprocal = pow(product, -1, modulus)
    band = [None] * len(points)
    for i in reversed(range(len(points))):
        u, v = points[i]
        slope = (y - v) * prefixes[i] * reciprocal % modulus
        z = (slope * slope - u - x) % modulus
        band[i] = z, (slope * (u - z) - v) % modulus
        reciprocal = reciprocal * (x - u) % modulus
    return band


def _odd_multiples(half_base, depth, curve=finney384):
    """Build the odd multiples of H below 2^(depth+1), with one inverse per level."""
    points = [half_base]
    shift = curve.add(half_base, half_base)
    for _ in range(depth):
        points.extend(_shifted_points(points, shift, curve.P))
        shift = curve.add(shift, shift)
    return points, shift


@dataclass(frozen=True)
class Window:
    half_base: tuple
    bits: int
    root: bytes
    curve: object

    def table(self):
        points, _ = _odd_multiples(self.half_base, self.bits - 1, self.curve)
        return Table([_encode_point(point, self.curve.WIDTH) for point in points], self.bits - 1)


class PublicTables:
    def __init__(self, public, bits, curve=finney384):
        if not 8 <= bits <= 18:
            raise ValueError('window outside tested construction range')
        key = curve.lift_x(int.from_bytes(public, 'big'))
        if key is None or len(public) != curve.WIDTH:
            raise ValueError('invalid funding key')
        self.curve = curve
        self.public = public
        self.bits = bits
        self.windows = []
        count, top = divmod(curve.N.bit_length(), bits)
        # A signed one-bit window would have depth zero. Merge it with the
        # adjacent full window so every opening uses an ordinary Merkle path.
        if top == 1:
            count -= 1
            top += bits
        self.widths = [bits] * count + ([top] if top else [])
        bias = None
        for base in (curve.G, _negative(key, curve.P)):
            half = curve.multiply((curve.N + 1) // 2, base)
            for w in self.widths:
                points, following = _odd_multiples(half, w - 1, curve)
                root = Table([_encode_point(pt, curve.WIDTH) for pt in points], w - 1).root
                self.windows.append(Window(half, w, root, curve))
                # sign*(2i+1)*H = d*A - (2^w-1)*H.
                bias = curve.add(bias, _negative(points[-1], curve.P))
                half = following
        entries = []
        # At most two offsets give equal x at each addition; an infinite
        # correction can rule out one more. The count must cover every trace.
        depth = max(8, (2 * (len(self.windows) + 1) + 1).bit_length())
        start = curve.G
        for _ in range(1 << depth):
            finish = _negative(curve.add(start, bias), curve.P)
            entries.append(_encode_point(start, curve.WIDTH) + _encode_point(finish, curve.WIDTH)
                           if finish else b"")
            start = curve.add(start, curve.G)
        self.offsets = Table(entries, depth)


def _repeat(n, *body):
    return b''.join(body) if n == 1 else static_repeat(n, *body)


def _window_step(w, field_width=WIDTH):
    depth = w - 1
    width = (w + 7) // 8
    path_width = (depth + 7) // 8
    unused = 8 * width - w
    return b"".join((
        policy_op(PolicyOp.FROMALT, 9),
        emit(Op.SLICE, 13, 9, unused, 1, 1), policy_op(PolicyOp.NOT, 13, 13),
        emit(Op.SLICE, 9, 9, unused + 1, depth, width),
        policy_if(13, policy_op(MOD_SUB, 9, 10, 9, 11)),
        reconstructed_opening(depth, path_width, negate=13, width=field_width),
    ))


def _scalar_windows(widths, field_width=WIDTH):
    code, groups = [], []
    for w, group in groupby(widths):
        count = sum(1 for _ in group)
        width = (w + 7) // 8
        # This trial's HASH limit was 1,024 bytes, or 32 roots per batch.
        batch = max(n for n in range(1, min(32, count) + 1) if count % n == 0)
        batches = count // batch
        code.extend((
            policy_const(10, ((1 << (w - 1)) - 1).to_bytes(width, "big")),
            policy_const(11, (1 << (w - 1)).to_bytes(width, "big")),
            _repeat(batches, _repeat(batch, _window_step(w, field_width)),
                    emit(Op.HASH, STACK_DEST, 32, 1, stack_items(batch))),
        ))
        groups.extend([batch] * batches)
    return b"".join(code), groups


def _begin(tables, curve=finney384, challenge=challenge_program):
    """Authenticate the offset, saving the final correction below the scalar digits."""
    return b"".join((
        policy_const(14, curve.encoded(curve.P)), emit(Op.READ, 0, curve.WIDTH), emit(Op.READ, 1, curve.WIDTH),
        policy_const(6, curve.encoded(curve.N)), policy_op(MOD_SUB, 6, 1, 1, 6),
        policy_op(PolicyOp.TOALT, 0, 0), policy_op(PolicyOp.TOALT, 0, 1),
        challenge(tables.public), policy_op(PolicyOp.TOALT, 0, 0),
        emit(Op.READ, 6, (tables.offsets.bits + 7) // 8),
        _opening(tables.offsets.root, tables.offsets.bits, (0, 1, 2, 3), curve.WIDTH),
        policy_op(PolicyOp.FROMALT, 7), policy_op(PolicyOp.FROMALT, 8),
        policy_op(PolicyOp.TOALT, 0, 2), policy_op(PolicyOp.TOALT, 0, 3),
    ))


def _finish(width=WIDTH):
    return b"".join((
        policy_op(PolicyOp.FROMALT, 3), policy_op(PolicyOp.FROMALT, 2),
        _add_point(width), policy_op(PolicyOp.FROMALT, 9), emit(Op.VERIFY_EQUAL, 0, 9),
        _byte_slice(6, 1, width - 1, 1), emit(Op.SLICE, 6, 6, 7, 1, 1),
        _verify_literal(6, b"\x00"),
    ))


def program(tables, challenge=challenge_program):
    curve = tables.curve
    width = curve.WIDTH
    full, tail = divmod(width, 12)
    segments = [zeros(12)] * full + ([zeros(tail)] if tail else [])
    code = [_begin(tables, curve, challenge), emit(Op.JOIN, 12, len(segments), *segments)]
    bits = tables.bits
    top = tables.widths[-1] if tables.widths[-1] != bits else 0
    pad = 8 * width - curve.N.bit_length()
    for scalar in (7, 8):
        if top:
            code.extend((emit(Op.SLICE, 9, scalar, pad, top, (top + 7) // 8),
                         policy_op(PolicyOp.TOALT, 0, 9)))
        code.append(static_repeat((curve.N.bit_length() - top) // bits,
                                  emit(Op.SLICE, 9, INDEX_BY_ITERATION | scalar,
                                       pad + top, bits, (bits + 7) // 8),
                                  policy_op(PolicyOp.TOALT, 0, 9)))
    schedule, batches = _scalar_windows(tables.widths, width)
    code.append(static_repeat(2, schedule) if len(schedule) <= 255 else schedule * 2)
    roots = iter(window.root for window in tables.windows)
    group_roots = [sha256(b"".join(next(roots) for _ in range(n))).digest() for n in batches * 2]
    code.extend((emit(Op.HASH, 7, 32, 1, stack_items(len(group_roots))),
                 _verify_literal(7, sha256(b"".join(group_roots)).digest()),
                 _finish(width)))
    return b"".join(code)


def witness_stream(tables, message, signature):
    curve = tables.curve
    width = curve.WIDTH
    rx, s = signature[:width], signature[width:]
    e = curve.tagged_hash(b"challenge", rx + tables.public + message)
    digits = []
    for scalar in (s, e):
        k = int.from_bytes(scalar, 'big')
        for digit_width in tables.widths:
            digits.append(k % (1 << digit_width))
            k >>= digit_width
    summands, openings = [], []
    for window, digit in zip(tables.windows, digits, strict=True):
        scalar = 2 * digit - ((1 << window.bits) - 1)
        index = (abs(scalar) - 1) // 2
        table = window.table()
        openings.append(table.opening(index))
        point = _point(table.entries[index], width)
        summands.append(_negative(point, curve.P) if scalar < 0 else point)
    for index, entry in enumerate(tables.offsets.entries):
        if not entry:
            continue
        start, finish = _point(entry[:2 * width], width), _point(entry[2 * width:], width)
        current = start
        slopes = []
        for summand in [*summands, finish]:
            if current[0] == summand[0]:
                break
            slopes.append(_slope(current, summand, curve))
            current = curve.add(current, summand)
        else:
            if curve.encoded(current[0]) != rx or current[1] & 1:
                raise ValueError('signature verification failed')
            parts = [signature, index.to_bytes((tables.offsets.bits + 7) // 8, "big"), tables.offsets.opening(index)]
            for opening, slope in zip(openings, slopes[:-1], strict=True):
                parts.extend((opening[:width], slope, opening[2 * width:]))
            return b''.join(parts) + slopes[-1]
    raise ValueError('no acceptable starting offset')
