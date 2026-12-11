"""Independent reconstruction of the ladder's 4h design. See README.md."""

from bisect import bisect_right
from heapq import heapify, heappop, heappush


MAX_OUTPUT = 4_000_000
LENGTH_BASE = (3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27,
               31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258)
LENGTH_BITS = (0,) * 8 + (1,) * 4 + (2,) * 4 + (3,) * 4 + (4,) * 4 + (5,) * 4 + (0,)
HEADER_ORDER = (16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15)
REPEAT_BASE = (3, 3, 11)
REPEAT_BITS = (2, 3, 7)
LITERAL_COUNT = 286
DISTANCE_COUNT = 47


class Reject(ValueError):
    pass


def length_code(length):
    if not 3 <= length <= 258:
        raise ValueError("match length out of range")
    slot = bisect_right(LENGTH_BASE, length) - 1
    return 257 + slot, LENGTH_BITS[slot]


def distance_code(distance):
    if not 1 <= distance <= MAX_OUTPUT:
        raise ValueError("distance out of range")
    n = distance - 1
    if n < 4:
        return 3 + n, 0
    bits = n.bit_length() - 2
    return 3 + 2 * (bits + 1) + ((n >> bits) & 1), bits


def distance_range(symbol):
    slot = symbol - 3
    if slot < 4:
        return slot + 1, 0
    bits = slot // 2 - 1
    return 1 + ((2 + (slot & 1)) << bits), bits


def remember(recent, distance):
    if distance in recent:
        recent.remove(distance)
    recent.insert(0, distance)
    del recent[3:]


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 4
        self.buffer = self.bits = 0

    def get(self, width):
        while self.bits < width:
            if self.pos == len(self.data):
                raise Reject("truncated bitstream")
            self.buffer |= self.data[self.pos] << self.bits
            self.pos += 1
            self.bits += 8
        value = self.buffer & ((1 << width) - 1)
        self.buffer >>= width
        self.bits -= width
        return value


class Writer:
    def __init__(self, size):
        self.data = bytearray(size.to_bytes(4, "little"))
        self.buffer = self.bits = 0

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
                raise Reject("oversubscribed Huffman tree")
            first[width] = (first[width - 1] + counts[width - 1]) * 2
        if free and not (counts[1] == 1 and sum(counts) == 1):
            raise Reject("incomplete Huffman tree")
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
        raise Reject("invalid Huffman code")

    def write(self, dst, symbol):
        dst.put(*self.codes[symbol])


def huffman_widths(freq, limit):
    """Use a Huffman tree, flattening rare tails if the width limit binds."""
    while True:
        heap = [(count, i, i) for i, count in enumerate(freq) if count]
        widths = [0] * len(freq)
        if len(heap) <= 1:
            widths[heap[0][1] if heap else 0] = 1
            return widths
        heapify(heap)
        serial = len(freq)
        while len(heap) > 1:
            a, _, left = heappop(heap)
            b, _, right = heappop(heap)
            heappush(heap, (a + b, serial, (left, right)))
            serial += 1
        todo = [(heap[0][2], 0)]
        while todo:
            node, depth = todo.pop()
            if isinstance(node, int):
                widths[node] = depth
            else:
                todo.extend((child, depth + 1) for child in node)
        if max(widths) <= limit:
            return widths
        freq = [(f + 1) // 2 for f in freq]


def token_symbols(tokens):
    recent = []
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
        if distance > produced:
            raise ValueError("match exceeds available history")
        if distance in recent:
            dist, extra = recent.index(distance), 0
        else:
            dist, _ = distance_code(distance)
            extra = distance - distance_range(dist)[0]
        remember(recent, distance)
        produced += length
        yield lit, length - LENGTH_BASE[lit - 257], dist, extra
    yield 256, 0, None, 0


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
        if dist is not None:
            dst.put(length_extra, LENGTH_BITS[lit - 257])
            distances.write(dst, dist)
            if dist >= 3:
                dst.put(distance_extra, distance_range(dist)[1])
    return dst.finish()


def decode(data):
    if len(data) < 4:
        raise Reject("truncated size")
    size = int.from_bytes(data[:4], "little")
    if size > MAX_OUTPUT:
        raise Reject("declared size out of range")
    src = Reader(data)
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
                raise Reject("missing previous code length")
            count = REPEAT_BASE[symbol - 16] + src.get(REPEAT_BITS[symbol - 16])
            if count > LITERAL_COUNT + DISTANCE_COUNT - len(widths):
                raise Reject("code-length run exceeds alphabet")
            widths.extend([widths[-1] if symbol == 16 else 0] * count)
    if not widths[256]:
        raise Reject("missing end code")
    literals = Huffman(widths[:LITERAL_COUNT], 15)
    distances = Huffman(widths[LITERAL_COUNT:], 15)
    out = bytearray()
    recent = []
    while True:
        symbol = literals.read(src)
        if symbol == 256:
            break
        if symbol < 256:
            if len(out) == size:
                raise Reject("literal exceeds declared size")
            out.append(symbol)
            continue
        slot = symbol - 257
        length = LENGTH_BASE[slot] + src.get(LENGTH_BITS[slot])
        if (slot == 27 and length == 258) or length > size - len(out):
            raise Reject("invalid match length")
        dist = distances.read(src)
        if dist < 3:
            if dist >= len(recent):
                raise Reject("uninitialized recent distance")
            distance = recent[dist]
        else:
            base, bits = distance_range(dist)
            distance = base + src.get(bits)
        if distance > len(out):
            raise Reject("match exceeds available history")
        remember(recent, distance)
        start = len(out) - distance
        pattern = out[start:start + min(length, distance)]
        out.extend((pattern * ((length + len(pattern) - 1) // len(pattern)))[:length])
    if len(out) != size or src.pos != len(data) or src.buffer:
        raise Reject("incorrect output size, trailing bytes or nonzero padding")
    return bytes(out)
