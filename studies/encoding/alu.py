"""Independent grouped ALU model and an experimental variable-width alternative."""

from itertools import product

from packing import SCALARS, canonical

NAMES = ("ADD", "SUB", "NUMEQUAL", "LT", "AND", "OR", "XOR", "EQUAL", "BOOLAND", "BOOLOR")
ORDERED = ("SUB", "LT")


def compact(tag):
    # Group i with r8..r14 so each group fits exactly eight selectors.
    return 15 if tag == 0x30 else tag


def expand(tag):
    return 0x30 if tag == 15 else tag


def group_table():
    """Map the high five bits of each byte to an operation and two groups."""
    slots = [None] * 1024
    remaining = []
    for mode, name in enumerate(NAMES):
        groups = sorted({compact(canonical(name, t)) >> 3 for t in SCALARS})
        for a, b in product(groups, repeat=2):
            if name not in ORDERED and a > b:
                continue
            entry = (mode, a, b)
            if a < 4 and b < 4:
                # Consecutive codes keep the low five bits of local operands.
                slots[((mode >> 2) * 4 + a) * 32 + (mode & 3) * 4 + b] = entry
            else:
                remaining.append(entry)
    free = (i for i, entry in enumerate(slots) if entry is None)
    for entry in remaining:
        slots[next(free)] = entry
    return slots


TABLE = group_table()
INDEX = {entry: divmod(i, 32) for i, entry in enumerate(TABLE) if entry is not None}


def grouped(name, dst, a, b):
    a, b = compact(canonical(name, a)), compact(canonical(name, b))
    if name not in ORDERED and (a >> 3) > (b >> 3):
        a, b = b, a
    x, y = INDEX[NAMES.index(name), a >> 3, b >> 3]
    return bytes((0x80 | dst, x * 8 + (a & 7), y * 8 + (b & 7)))


def ungroup(x, y):
    entry = TABLE[(x >> 3) * 32 + (y >> 3)]
    if entry is None:
        return None
    mode, a, b = entry
    name = NAMES[mode]
    a, b = expand(a * 8 + (x & 7)), expand(b * 8 + (y & 7))
    if a != canonical(name, a) or b != canonical(name, b):
        return None
    return name, a, b


def direct(name, dst, a, b):
    """Use the original selectors. Bank reads take the four-byte form."""
    mode = NAMES.index(name)
    if (a | b) >= 64:
        return bytes((0x80 | dst, 0xc0 + mode, a, b))
    return bytes((0x80 | dst, ((mode >> 2) << 6) | a, ((mode & 3) << 6) | b))


def unpack_direct(payload):
    """Decode a complete short or extended operand field."""
    extended = payload[0] >= 0xc0
    if extended:
        prefix, a, b = payload
        mode = prefix - 0xc0
    else:
        x, y = payload
        mode = (x >> 6) * 4 + (y >> 6)
        a, b = x & 63, y & 63
    if mode >= len(NAMES):
        return None
    if extended and (a | b) < 64:
        raise ValueError("unnecessary extended form")
    if a not in SCALARS or b not in SCALARS:
        raise ValueError("invalid scalar")
    return NAMES[mode], a, b
