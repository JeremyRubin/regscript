"""Evaluate unsigned Finney windows using the experimental modular arithmetic."""

from hashlib import sha256

from finney384 import N, P, WIDTH, encoded, tagged_hash
from finney_register import _opening, _trace, _verify_literal, challenge_program
from register_fips205 import BYTE_UNITS, INDEX_BY_ITERATION, emit, static_repeat, zeros
from register_vm import Op, PolicyOp, STACK_DEST, hash_widths, policy_const, policy_if, policy_op, stack_items


def _sub(dst, a, b):
    return policy_op(0x21, dst, a, b, 14)


def _mul(dst, a, b):
    return policy_op(0x22, dst, a, b, 14)


def _check_distinct_x():
    return (policy_op(PolicyOp.EQUAL, 8, 0, 2) + policy_op(PolicyOp.NOT, 8, 8)
            + policy_op(PolicyOp.VERIFY, 0, 8))


def _finish_point():
    return b"".join((
        _mul(4, 6, 6), _sub(4, 4, 0), _sub(4, 4, 2),
        _sub(5, 0, 4), _mul(5, 6, 5), _sub(1, 5, 1), policy_op(PolicyOp.MOVE, 0, 4),
    ))


def _add_point(width=WIDTH):
    """Use a witnessed slope to add (r2,r3) into (r0,r1), both finite."""
    return b"".join((
        _check_distinct_x(), emit(Op.READ, 6, width), _sub(7, 2, 0), _sub(8, 3, 1),
        _mul(7, 6, 7), emit(Op.VERIFY_EQUAL, 7, 8), _finish_point(),
    ))


def reconstructed_opening(depth, path_width, *, negate=None, width=WIDTH):
    """Read x2, slope and siblings, push the root, and add the signed point.

    r9 selects the leaf and r14 holds the modulus. For signed tables the
    boolean in the negate register selects negation and r12 holds field zero.
    """
    return b"".join((
        emit(Op.READ, 2, width), emit(Op.READ, 6, width), _check_distinct_x(),
        # Given the slope and the current point, the line determines y2.
        _sub(7, 0, 2), _mul(7, 6, 7), _sub(3, 1, 7),
        policy_if(negate, _sub(3, 12, 3)) if negate is not None else b"",
        emit(Op.HASH, 7, 32, 2, 2, 3),
        emit(Op.PATH, STACK_DEST, zeros(0), 9, depth, hash_widths(path_width, 32), 7),
        _finish_point(),
    ))


def program(tables, *, reconstruct=False):
    width = tables.bits // 8
    count = len(tables.windows)
    batch = 24
    batches, remainder = divmod(count, batch)
    if remainder or not 2 <= batches <= 32:
        raise ValueError("expected two to 32 complete batches of 24 roots")
    group_digests = [
        sha256(b"".join(w.root for w in tables.windows[i:i + batch])).digest()
        for i in range(0, count, batch)
    ]
    commitment = sha256(b"".join(group_digests)).digest()
    add_point = _add_point()

    def push_digits(src):
        # Put the least-significant window on top of the alternate stack.
        return static_repeat(WIDTH // width,
                             emit(Op.SLICE, 9, BYTE_UNITS | INDEX_BY_ITERATION | src, 0, width, width),
                             policy_op(PolicyOp.TOALT, 0, 9))

    # Scalars come off in s, e order. The primary stack contains only roots
    # from the current batch above the digests of preceding batches.
    window = b"".join((
        policy_op(PolicyOp.FROMALT, 6), emit(Op.READ, 2, WIDTH), emit(Op.READ, 3, WIDTH),
        emit(Op.HASH, 7, 32, 2, 2, 3),
        emit(Op.PATH, STACK_DEST, zeros(0), 6, tables.bits, hash_widths(width, 32), 7),
        add_point,
    ))
    if reconstruct:
        window = policy_op(PolicyOp.FROMALT, 9) + reconstructed_opening(tables.bits, width)
    return b"".join((
        emit(Op.READ, 0, WIDTH), policy_op(PolicyOp.MOVE, 12, 0),
        emit(Op.READ, 13, WIDTH), policy_const(14, encoded(N)), policy_op(0x21, 7, 13, 13, 14),
        challenge_program(tables.public), push_digits(0), push_digits(13),
        policy_const(14, encoded(P)), emit(Op.READ, 6, 1),
        _opening(tables.offsets.root, 8, (0, 1, 10, 11)),
        static_repeat(batches, static_repeat(batch, window),
                      emit(Op.HASH, STACK_DEST, 32, 1, stack_items(batch))),
        emit(Op.HASH, 7, 32, 1, stack_items(batches)), _verify_literal(7, commitment),
        policy_op(PolicyOp.MOVE, 2, 10), policy_op(PolicyOp.MOVE, 3, 11), add_point,
        emit(Op.VERIFY_EQUAL, 0, 12), emit(Op.SLICE, 6, BYTE_UNITS | 1, WIDTH - 1, 1, 1),
        emit(Op.SLICE, 6, 6, 7, 1, 1), _verify_literal(6, b"\x00"),
    ))


def witness_stream(tables, message, signature, *, reconstruct=False):
    rx, s = signature[:WIDTH], signature[WIDTH:]
    e = tagged_hash(b"challenge", rx + tables.public + message)
    width = tables.bits // 8
    digits = [int.from_bytes(scalar[i:i + width], "big") for scalar in (s, e)
              for i in reversed(range(0, WIDTH, width))]
    index, openings, trace = _trace(tables, digits)

    def slope(step):
        (x, y), (u, v), _ = step
        return encoded((v - y) * pow((u - x) % P, -1, P) % P)

    args = [signature, bytes([index]), tables.offsets.opening(index)]
    for opening, step in zip(openings, trace[:-1], strict=True):
        if reconstruct:
            args.extend((opening[:WIDTH], slope(step), opening[2 * WIDTH:]))
        else:
            args.extend((opening, slope(step)))
    args.append(slope(trace[-1]))
    return b"".join(args)
