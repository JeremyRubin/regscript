"""Reuse each signed Finney window table across interleaved lanes of scalar bits."""

from hashlib import sha256

from finney384 import G, N, P, WIDTH, add, encoded, lift_x, multiply, tagged_hash
from finney_register import Table, _encode_point, _multiples, _negative, _point, _verify_literal
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, emit, static_repeat, zeros
from register_vm import Op, PolicyOp, policy_const, policy_op, stack_items
from signed_windows import _begin, _finish, _repeat, _shifted_points, _slope, _window_step
from windowed import _mul, _sub


BITS = 16


def _table(base, lanes):
    """Commit to the half of a strided 16-bit table with the high digit bit set."""
    teeth = [base]
    for _ in range(1, BITS):
        teeth.append(multiply(1 << lanes, teeth[-1]))
    total = None
    for tooth in teeth:
        total = add(total, tooth)
    center = multiply((N + 1) // 2, total)
    # Subtracting total/2 maps complementary digits to opposite points.
    # The centered digits are odd signed sums of the teeth divided by two.
    # The high tooth dominates all lower teeth, so these sums never vanish.
    points = [add(teeth[-1], _negative(center))]
    for tooth in teeth[:-1]:
        points.extend(_shifted_points(points, tooth))
    return Table([_encode_point(point) for point in points], BITS - 1), center


class PublicTables:
    def __init__(self, public, lanes):
        if lanes not in (2, 4, 8):
            raise ValueError("expected two, four or eight lanes")
        key = lift_x(int.from_bytes(public, "big"))
        if len(public) != WIDTH or key is None:
            raise ValueError("invalid funding key")
        self.public, self.lanes, self.bits = public, lanes, BITS
        self.bases = []
        self.roots = []
        centers = None
        for base in (G, _negative(key)):
            for _ in range(8 * WIDTH // (lanes * BITS)):
                tree, center = _table(base, lanes)
                self.bases.append(base)
                self.roots.append(tree.root)
                centers = add(centers, center)
                base = multiply(1 << (lanes * BITS), base)

        # One doubling between lanes gives the starting point coefficient
        # 2^(lanes-1). Each lane subtracts the same sum of table centers.
        bias = _negative(multiply((1 << lanes) - 1, centers))
        entries = []
        for start in _multiples(G, 8):
            finish = _negative(add(multiply(1 << (lanes - 1), start), bias))
            entries.append(_encode_point(start) + _encode_point(finish) if finish else b"")
        self.offsets = Table(entries, 8)


def _double():
    """Verify the tangent slope and double the finite accumulator in r0,r1."""
    # The accumulator starts on Finney's odd prime-order group. A finite
    # member has nonzero y, so 2*y specifies a unique tangent slope.
    return b"".join((
        emit(Op.READ, 6, WIDTH), _sub(7, 12, 1), _sub(7, 1, 7),
        _mul(8, 0, 0), _sub(9, 12, 8), _sub(8, 8, 9), _sub(8, 8, 9),
        _mul(7, 6, 7), emit(Op.VERIFY_EQUAL, 7, 8),
        _mul(7, 6, 6), _sub(7, 7, 0), _sub(7, 7, 0),
        _sub(8, 0, 7), _mul(8, 6, 8), _sub(1, 8, 1), policy_op(PolicyOp.MOVE, 0, 7),
    ))


def program(tables):
    lanes = tables.lanes
    count = len(tables.roots)
    code = [_begin(tables), policy_const(12, encoded(0))]
    # In each block of lanes*BITS scalar bits, form a digit from every
    # lanes-th bit. Push digits in reverse order for the Horner evaluation.
    size = BITS * lanes // 8
    for lane in range(lanes):
        for scalar in (7, 8):
            code.append(static_repeat(
                count // 2, emit(Op.SLICE, 4, BYTE_UNITS | INDEX_BY_ITERATION | scalar, 0, size, size),
                policy_op(PolicyOp.MOVE, 5, zeros(2)),
                static_repeat(BITS, emit(Op.SLICE, 6, INDEX_BY_ITERATION | 4, 0, lanes, 1),
                              emit(Op.SLICE, 6, 6, 7 - lane, 1, 1), emit(Op.JOIN_BITS, 5, 5, 6, 1, 2)),
                policy_op(PolicyOp.TOALT, 0, 5),
            ))
    commitment = sha256(b"".join(tables.roots)).digest()
    lane_code = (static_repeat(count, _window_step(BITS))
                 + emit(Op.HASH, 7, 32, 1, stack_items(count)) + _verify_literal(7, commitment))
    code.extend((policy_const(10, b"\x7f\xff"), policy_const(11, b"\x80\x00"),
                 lane_code, _repeat(lanes - 1, _double(), lane_code), _finish()))
    return b"".join(code)


def _openings(tables, scalars):
    lanes = tables.lanes
    result = [[] for _ in range(lanes)]
    for index, base in enumerate(tables.bases):
        scalar, window = divmod(index, len(tables.bases) // 2)
        value = scalars[scalar] >> (window * lanes * BITS)
        tree, _ = _table(base, lanes)
        for lane in range(lanes):
            digit = sum(((value >> (lane + lanes * i)) & 1) << i for i in range(BITS))
            high = digit >> (BITS - 1)
            leaf = (digit if high else ((1 << BITS) - 1 - digit)) & ((1 << (BITS - 1)) - 1)
            opening = tree.opening(leaf)
            point = _point(opening[:2 * WIDTH])
            result[lane].append((point if high else _negative(point), opening))
    return result


def _trace(start, lanes):
    current = start
    result = []
    for i, openings in enumerate(reversed(lanes)):
        if i:
            x, y = current
            result.append(encoded(3 * x * x * pow(2 * y, -1, P) % P))
            current = add(current, current)
        for point, opening in openings:
            if current[0] == point[0]:
                return None
            result.extend((opening[:WIDTH], _slope(current, point), opening[2 * WIDTH:]))
            current = add(current, point)
    return current, result


def witness_stream(tables, message, signature):
    rx = signature[:WIDTH]
    e = tagged_hash(b"challenge", rx + tables.public + message)
    lanes = _openings(tables, (int.from_bytes(signature[WIDTH:], "big"), int.from_bytes(e, "big")))
    for index, entry in enumerate(tables.offsets.entries):
        if not entry:
            continue
        start, finish = _point(entry[:2 * WIDTH]), _point(entry[2 * WIDTH:])
        trace = _trace(start, lanes)
        if trace is None:
            continue
        current, parts = trace
        if current[0] == finish[0]:
            continue
        nonce = add(current, finish)
        if encoded(nonce[0]) != rx or nonce[1] & 1:
            raise ValueError("signature verification failed")
        return b"".join((signature, bytes([index]), tables.offsets.opening(index),
                         *parts, _slope(current, finish)))
    raise ValueError("no acceptable starting offset")
