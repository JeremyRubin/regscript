"""Independent reader and writer for 4HALF Compression (Julian Moik's 4H)."""

from bisect import bisect_right
from heapq import merge
from itertools import accumulate


MAX_OUTPUT = 4_000_000
LENGTH_BITS = (0,) * 8 + tuple(i for i in range(1, 6) for _ in range(4)) + tuple(range(8, 16))
DISTANCE_BITS = (0,) * 4 + tuple(i for i in range(1, 14) for _ in range(2)) + tuple(range(15, 22))
LENGTH_BASE = tuple(accumulate((1 << bits for bits in LENGTH_BITS[:-1]), initial=3))
DISTANCE_BASE = tuple(accumulate((1 << bits for bits in DISTANCE_BITS[:-1]), initial=1))
MAX_MATCH = LENGTH_BASE[-1] + (1 << LENGTH_BITS[-1]) - 1
HEADER_ORDER = (16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15)
REPEAT_BASE = (3, 3, 11)
REPEAT_BITS = (2, 3, 7)
LITERAL_COUNT = 256 + 4 * len(LENGTH_BITS)
DISTANCE_COUNT = len(DISTANCE_BITS)


class Reject(ValueError):
    pass


def length_code(length):
    if not 3 <= length <= MAX_MATCH:
        raise ValueError("match length out of range")
    slot = bisect_right(LENGTH_BASE, length) - 1
    return 256 + slot, LENGTH_BITS[slot]


def distance_code(distance):
    if not 1 <= distance <= MAX_OUTPUT:
        raise ValueError("distance out of range")
    slot = bisect_right(DISTANCE_BASE, distance) - 1
    return slot, DISTANCE_BITS[slot]


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0
        self.buffer = self.bits = 0

    def get(self, width):
        while self.bits < width:
            if self.pos == len(self.data):
                raise Reject("truncated")
            self.buffer |= self.data[self.pos] << self.bits
            self.pos += 1
            self.bits += 8
        value = self.buffer & ((1 << width) - 1)
        self.buffer >>= width
        self.bits -= width
        return value


class Writer:
    def __init__(self, size):
        self.data = bytearray()
        self.buffer = self.bits = 0
        self.put(size, 22)

    def put(self, value, width):
        self.buffer |= value << self.bits
        self.bits += width
        while self.bits >= 8:
            self.data.append(self.buffer & 255)
            self.buffer >>= 8
            self.bits -= 8

    def finish(self):
        if self.bits:
            self.data.append(self.buffer)
        return bytes(self.data)


class Huffman:
    def __init__(self, widths, limit):
        counts = [0] * (limit + 1)
        for width in widths:
            if width:
                counts[width] += 1
        free = 1
        first = [0] * (limit + 1)
        for width in range(1, limit + 1):
            free = 2 * free - counts[width]
            if free < 0:
                raise Reject("incomplete-code")
            first[width] = (first[width - 1] + counts[width - 1]) * 2
        if free:
            raise Reject("incomplete-code")
        self.codes = [None] * len(widths)
        self.lookup = {}
        self.depth = max(widths)
        for symbol, width in enumerate(widths):
            if width:
                code = first[width]
                first[width] += 1
                self.lookup[(1 << width) | code] = symbol
                # RFC 1951 Huffman codes traverse MSB first within an LSB-first stream.
                reversed_code = int(format(code, f"0{width}b")[::-1], 2)
                self.codes[symbol] = (reversed_code, width)

    def read(self, src):
        prefix = 1
        for _ in range(self.depth):
            prefix = 2 * prefix + src.get(1)
            symbol = self.lookup.get(prefix)
            if symbol is not None:
                return symbol
        raise AssertionError("complete Huffman tree has an unreachable prefix")

    def write(self, dst, symbol):
        dst.put(*self.codes[symbol])


def huffman_widths(freq, limit):
    """Find minimum-cost bounded widths by binary package-merge."""
    leaves = sorted((count, i, i) for i, count in enumerate(freq) if count)
    widths = [0] * len(freq)
    if len(leaves) < 2:
        # Even an unused distance alphabet has to describe a complete tree.
        used = leaves[0][1] if leaves else 0
        widths[used] = widths[1 if used == 0 else 0] = 1
        return widths

    wanted = 2 * len(leaves) - 2
    level = leaves
    serial = len(freq)
    for _ in range(1, limit):
        packages = []
        for i in range(1, len(level), 2):
            left, right = level[i - 1], level[i]
            packages.append((left[0] + right[0], serial, (left[2], right[2])))
            serial += 1
        level = list(merge(leaves, packages))[:wanted]

    pending = [item[2] for item in level[:wanted]]
    while pending:
        node = pending.pop()
        if isinstance(node, int):
            widths[node] += 1
        else:
            pending.extend(node)
    return widths


def token_symbols(tokens):
    recent = [1, 2, 3]
    produced = 0
    for token in tokens:
        if isinstance(token, int):
            if not 0 <= token < 256:
                raise ValueError("invalid literal")
            produced += 1
            yield token, 0, None, 0
            continue
        length, distance = token
        lit, _ = length_code(length)
        if not 1 <= distance <= produced:
            raise ValueError("match exceeds available history")
        if distance in recent:
            index = recent.index(distance)
            lit += (1 + index) * len(LENGTH_BITS)
            recent.pop(index)
            dist, extra = None, 0
        else:
            dist, _ = distance_code(distance)
            extra = distance - DISTANCE_BASE[dist]
            recent.pop()
        recent.insert(0, distance)
        produced += length
        slot = (lit - 256) % len(LENGTH_BITS)
        yield lit, length - LENGTH_BASE[slot], dist, extra


def code_lengths(tokens):
    literals = [0] * LITERAL_COUNT
    distances = [0] * DISTANCE_COUNT
    for lit, _, dist, _ in token_symbols(tokens):
        literals[lit] += 1
        if dist is not None:
            distances[dist] += 1
    return huffman_widths(literals, 15), huffman_widths(distances, 15)


def header_runs(widths):
    pos = 0
    while pos < len(widths):
        width = widths[pos]
        end = pos + 1
        while end < len(widths) and widths[end] == width:
            end += 1
        count = end - pos
        pos = end
        if width:
            yield width, 0
            count -= 1
        while count >= 3:
            symbol = 16 if width else (18 if count >= 11 else 17)
            base, bits = REPEAT_BASE[symbol - 16], REPEAT_BITS[symbol - 16]
            run = min(count, base + (1 << bits) - 1)
            yield symbol, run - base
            count -= run
        for _ in range(count):
            yield width, 0


def encode_tokens(size, tokens):
    if not 0 <= size <= MAX_OUTPUT:
        raise ValueError("declared size out of range")
    tokens = list(tokens)
    if sum(1 if isinstance(token, int) else token[0] for token in tokens) != size:
        raise ValueError("token sizes differ from declared size")
    literal_widths, distance_widths = code_lengths(tokens)
    runs = list(header_runs(literal_widths + distance_widths))
    freq = [0] * len(HEADER_ORDER)
    for symbol, _ in runs:
        freq[symbol] += 1
    meta_widths = huffman_widths(freq, 7)
    count = max(4, 1 + max(i for i, symbol in enumerate(HEADER_ORDER) if meta_widths[symbol]))
    dst = Writer(size)
    dst.put(count - 4, 4)
    for symbol in HEADER_ORDER[:count]:
        dst.put(meta_widths[symbol], 3)
    meta = Huffman(meta_widths, 7)
    for symbol, extra in runs:
        meta.write(dst, symbol)
        if symbol >= 16:
            dst.put(extra, REPEAT_BITS[symbol - 16])
    literals, distances = Huffman(literal_widths, 15), Huffman(distance_widths, 15)
    for lit, length_extra, dist, distance_extra in token_symbols(tokens):
        literals.write(dst, lit)
        if lit >= 256:
            dst.put(length_extra, LENGTH_BITS[(lit - 256) % len(LENGTH_BITS)])
        if dist is not None:
            distances.write(dst, dist)
            dst.put(distance_extra, DISTANCE_BITS[dist])
    return dst.finish()


def decode(data, *, check_match=None):
    src = Reader(data)
    size = src.get(22)
    if size > MAX_OUTPUT:
        raise Reject("output-limit")
    meta_widths = [0] * len(HEADER_ORDER)
    for symbol in HEADER_ORDER[:4 + src.get(4)]:
        meta_widths[symbol] = src.get(3)
    meta = Huffman(meta_widths, 7)
    widths = []
    while len(widths) < LITERAL_COUNT + DISTANCE_COUNT:
        symbol = meta.read(src)
        if symbol < 16:
            widths.append(symbol)
        else:
            if symbol == 16 and not widths:
                raise Reject("first-repeat")
            count = REPEAT_BASE[symbol - 16] + src.get(REPEAT_BITS[symbol - 16])
            if count > LITERAL_COUNT + DISTANCE_COUNT - len(widths):
                raise Reject("repeat-overrun")
            widths.extend([widths[-1] if symbol == 16 else 0] * count)
    literals = Huffman(widths[:LITERAL_COUNT], 15)
    distances = Huffman(widths[LITERAL_COUNT:], 15)
    out = bytearray()
    recent = [1, 2, 3]
    while len(out) < size:
        symbol = literals.read(src)
        if symbol < 256:
            out.append(symbol)
            continue
        kind, slot = divmod(symbol - 256, len(LENGTH_BITS))
        length = LENGTH_BASE[slot] + src.get(LENGTH_BITS[slot])
        if kind:
            distance = recent.pop(kind - 1)
        else:
            dist = distances.read(src)
            distance = DISTANCE_BASE[dist] + src.get(DISTANCE_BITS[dist])
            recent.pop()
        # A new-distance symbol may deliberately insert a duplicate.
        recent.insert(0, distance)
        if distance > len(out):
            raise Reject("distance")
        if length > size - len(out):
            raise Reject("overrun")
        if check_match is not None:
            check_match(len(out), length, distance)
        start = len(out) - distance
        pattern = out[start:start + min(length, distance)]
        out.extend((pattern * ((length + len(pattern) - 1) // len(pattern)))[:length])
    if src.buffer:
        raise Reject("padding")
    if src.pos != len(data):
        raise Reject("trailing")
    return bytes(out)
