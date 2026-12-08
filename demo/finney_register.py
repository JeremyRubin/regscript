"""Compile the Finney-384 Schnorr verification equation into Register Script."""

from dataclasses import dataclass
from hashlib import sha256

from finney384 import G, N, P, WIDTH, add, encoded, lift_x, sha256_tag_digest, tagged_hash
from finney_field import chord_program, chord_witness
from register_fips205 import BYTE_UNITS, LITERAL, emit, zeros
from register_vm import Op, PolicyOp, hash_widths, policy_const, policy_if, policy_op
from script_vm import encode_script_num


def _negative(point, modulus=P):
    return None if point is None else (point[0], (-point[1]) % modulus)


def _encode_point(point, width=WIDTH):
    return b"".join(value.to_bytes(width, "big") for value in point)


def _point(data, width=WIDTH):
    return int.from_bytes(data[:width], "big"), int.from_bytes(data[width:], "big")


def _multiples(base, bits):
    """Build [1..2^bits] * base, with one batch inversion per doubling of the table."""
    points = [base]
    for _ in range(bits):
        x, y = points[-1]
        product = 1
        prefixes = []
        for u, _ in points[:-1]:
            prefixes.append(product)
            product = product * (x - u) % P
        reciprocal = pow(product, -1, P)
        band = [None] * len(points)
        band[-1] = add(points[-1], points[-1])
        for i in reversed(range(len(prefixes))):
            u, v = points[i]
            slope = (y - v) * prefixes[i] * reciprocal % P
            z = (slope * slope - x - u) % P
            band[i] = z, (slope * (u - z) - v) % P
            reciprocal = reciprocal * (x - u) % P
        points.extend(band)
    return points


class Table:
    """Merkle tree in the wire format checked by the existing PATH instruction."""
    def __init__(self, entries, bits):
        self.entries = entries
        self.bits = bits
        width = (bits + 7) // 8
        nodes = [sha256(entry).digest() for entry in entries]
        self.levels = [nodes]
        for h in range(1, bits + 1):
            prefix = h.to_bytes(width, "big")
            nodes = [sha256(prefix + (i // 2).to_bytes(width, "big") + nodes[i] + nodes[i + 1]).digest()
                     for i in range(0, len(nodes), 2)]
            self.levels.append(nodes)
        self.root, = nodes

    def opening(self, index):
        proof = [self.entries[index]]
        for level in self.levels[:-1]:
            proof.append(level[index ^ 1])
            index >>= 1
        return b"".join(proof)


@dataclass(frozen=True)
class Window:
    base: tuple
    bits: int
    root: bytes

    def table(self):
        return _window_table(self.base, self.bits)


def _window_table(base, bits):
    return Table([_encode_point(point) for point in _multiples(base, bits)], bits)


class PublicTables:
    """All commitments are derived exclusively from the x-only spending key."""
    def __init__(self, public, bits=16):
        if len(public) != WIDTH or bits not in (8, 16):
            raise ValueError("expected a 48-byte public key and an 8- or 16-bit window")
        key = lift_x(int.from_bytes(public, "big"))
        if key is None:
            raise ValueError("invalid Finney-384 x-only public key")
        self.public = public
        self.bits = bits
        self.windows = []
        correction = None
        for base in (G, _negative(key)):
            for _ in range(384 // bits):
                table = _window_table(base, bits)
                self.windows.append(Window(base, bits, table.root))
                correction = add(correction, base)
                # The last entry is 2^bits times this window's base.
                base = _point(table.entries[-1])
        entries = []
        for start in _multiples(G, 8):
            end = _negative(add(start, correction))
            entries.append(_encode_point(start) + _encode_point(end) if end is not None else b"")
        self.offsets = Table(entries, 8)


def _verify_literal(register, literal):
    return emit(Op.VERIFY_EQUAL, register, LITERAL, len(literal)) + literal


def _byte_slice(dst, src, offset, size):
    return emit(Op.SLICE, dst, BYTE_UNITS | src, offset, size, size)


def _less_than_order(src):
    """Unsigned comparison of a 48-byte big-endian scalar against the fixed order."""
    current, limit, equal, less = 6, 7, 8, 9
    code = bytearray(policy_const(less, b""))
    for i, value in reversed(list(enumerate(encoded(N)))):
        code.extend(_byte_slice(current, src, i, 1))
        code.extend(policy_const(limit, bytes([value])))
        code.extend(policy_op(PolicyOp.EQUAL, equal, current, limit))
        # LT takes signed little-endian ScriptNums. Append a zero sign byte.
        compare = (emit(Op.JOIN, current, 2, current, zeros(1))
                   + policy_const(limit, encode_script_num(value))
                   + policy_op(PolicyOp.LT, less, current, limit))
        code.extend(policy_if(equal, b"", compare))
    code.extend(policy_op(PolicyOp.VERIFY, 0, less))
    return bytes(code)


def _opening(root, bits, registers, width=WIDTH):
    """Use the unsigned index in r6 to authenticate the coordinates read from the stream."""
    return (b"".join(emit(Op.READ, reg, width) for reg in registers)
            + emit(Op.HASH, 7, 32, len(registers), *registers)
            + emit(Op.PATH, 7, zeros(0), 6, bits, hash_widths((bits + 7) // 8, 32), 7)
            + _verify_literal(7, root))


def challenge_program(public_x):
    """Replace R.x in r0 with the 48-byte challenge over the current transaction."""
    if len(public_x) != WIDTH:
        raise ValueError("Finney-384 public key must be 48 bytes")
    rx, message, public, tag, first = range(5)
    return b"".join((
        emit(Op.SIGHASH, message, 0),
        policy_const(public, public_x),
        policy_const(tag, sha256_tag_digest(b"challenge", 1)),
        emit(Op.HASH, first, 32, 5, tag, tag, rx, public, message),
        policy_const(tag, sha256_tag_digest(b"challenge", 2)),
        emit(Op.HASH, rx, 16, 5, tag, tag, rx, public, message),
        emit(Op.JOIN, rx, 2, first, rx),
    ))


def program(tables):
    # Preserve the signed R.x and scalar while computing the tagged hash.
    chunks = [emit(Op.READ, 0, WIDTH), emit(Op.READ, 1, WIDTH), _less_than_order(1),
              policy_op(PolicyOp.TOALT, 0, 0), policy_op(PolicyOp.TOALT, 0, 1),
              challenge_program(tables.public), policy_op(PolicyOp.TOALT, 0, 0),
              emit(Op.READ, 6, 1), _opening(tables.offsets.root, 8, (0, 1, 2, 3)),
              policy_op(PolicyOp.FROMALT, 7), policy_op(PolicyOp.FROMALT, 8),
              policy_op(PolicyOp.TOALT, 0, 2), policy_op(PolicyOp.TOALT, 0, 3)]
    width = tables.bits // 8
    # The prover opens the s windows first, each scalar least-significant window first.
    for scalar in (7, 8):
        for pos in range(0, WIDTH, width):
            chunks.extend((_byte_slice(9, scalar, pos, width), policy_op(PolicyOp.TOALT, 0, 9)))
    chord = chord_program()
    for window in tables.windows:
        chunks.extend((policy_op(PolicyOp.FROMALT, 6), _opening(window.root, window.bits, (2, 3)),
                       emit(Op.READ, 4, WIDTH), emit(Op.READ, 5, WIDTH), chord,
                       policy_op(PolicyOp.MOVE, 0, 4), policy_op(PolicyOp.MOVE, 1, 5)))
    # The last sum is checked directly against the original R.x and an even y.
    chunks.extend((policy_op(PolicyOp.FROMALT, 3), policy_op(PolicyOp.FROMALT, 2),
                   policy_op(PolicyOp.FROMALT, 4), emit(Op.READ, 5, WIDTH), chord,
                   _byte_slice(6, 5, WIDTH - 1, 1), emit(Op.SLICE, 6, 6, 7, 1, 1),
                   _verify_literal(6, b"\x00")))
    return b"".join(chunks)


def _trace(tables, digits):
    """Choose an offset avoiding equal x coordinates at every finite chord."""
    summands = []
    openings = []
    for window, digit in zip(tables.windows, digits, strict=True):
        table = window.table()
        openings.append(table.opening(digit))
        summands.append(_point(table.entries[digit]))
    for index, entry in enumerate(tables.offsets.entries):
        if not entry:
            continue
        start, correction = _point(entry[:2 * WIDTH]), _point(entry[2 * WIDTH:])
        current = start
        trace = []
        for summand in [*summands, correction]:
            if current[0] == summand[0]:
                break
            result = add(current, summand)
            trace.append((current, summand, result))
            current = result
        else:
            return index, openings, trace
    raise ValueError("no nonexceptional Finney-384 addition trace")


def witness_stream(tables, message, signature):
    if len(signature) != 2 * WIDTH:
        raise ValueError("Finney-384 signature must be 96 bytes")
    rx, s = signature[:WIDTH], signature[WIDTH:]
    raw_challenge = tagged_hash(b"challenge", rx + tables.public + message)
    width = tables.bits // 8
    digits = [int.from_bytes(value[i:i + width], "big") for value in (s, raw_challenge)
              for i in reversed(range(0, WIDTH, width))]
    index, openings, trace = _trace(tables, digits)
    parts = [signature, bytes([index]), tables.offsets.opening(index)]
    for opening, step in zip(openings, trace[:-1], strict=True):
        parts.extend((opening, _encode_point(step[2]), chord_witness(*step)))
    last = trace[-1]
    if encoded(last[2][0]) != rx or last[2][1] & 1 or int.from_bytes(s, "big") >= N:
        raise ValueError("signature does not satisfy the Finney-384 verification equation")
    parts.extend((encoded(last[2][1]), chord_witness(*last)))
    return b"".join(parts)
