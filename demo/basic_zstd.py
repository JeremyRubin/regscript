"""Standalone compact Zstd encoder for P2MR candidates, independent of relay."""

from bisect import bisect_right

from inline_repeat import compact_size
from p2mr_transport import LIMIT, WHOLE_LIMIT, ZSTD
from page_schedule import PAGE_BYTES, PagePlan


def _inverse_table(counts):
    """Invert the predefined FSE table into (symbol, successor) -> state, bits."""
    size = sum(map(abs, counts))
    step = size // 2 + size // 8 + 3
    # All low-probability symbols in these tables form a suffix. They take
    # the high states in descending order, skipped by the normal spread.
    high = size - counts.count(-1)
    spread = [(i * step) % size for i in range(size)]
    states = [i for i in spread if i < high] + list(reversed(range(high, size)))
    symbols = [i for i, count in enumerate(counts) for _ in range(abs(count))]
    table = [[None] * size for _ in counts]
    next_index = list(map(abs, counts))
    for state, symbol in sorted(zip(states, symbols, strict=True)):
        index = next_index[symbol]
        next_index[symbol] += 1
        width = size.bit_length() - index.bit_length()
        base = (index << width) - size
        for bits in range(1 << width):
            table[symbol][base + bits] = state, bits, width
    return table


# RFC 8878 predefined distributions. The final length base is an exclusive
# bound so the spacing between adjacent bases always gives the extra bits.
_LL = _inverse_table([4, 3] + [2] * 11 + [1] * 3 + [2] * 9 + [3, 2] + [1] * 5 + [-1] * 4)
_OF = _inverse_table([1] * 6 + [2] * 3 + [1] * 15 + [-1] * 5)
_ML = _inverse_table([1, 4, 3] + [2] * 6 + [1] * 37 + [-1] * 7)
_LL_BASE = (*range(16), 16, 18, 20, 22, 24, 28, 32, 40, 48, 64, 128, 256,
            512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072)
_ML_BASE = (*range(3, 35), 35, 37, 39, 41, 43, 47, 51, 59, 67, 83, 99, 131,
            259, 515, 1027, 2051, 4099, 8195, 16387, 32771, 65539, 131075)


def _sequences(sequences):
    count = len(sequences)
    if not count:
        return b"\x00"
    # Five-byte matches cap the count at 131072 // 5. Mode zero selects
    # predefined tables for all three alphabets.
    out = bytearray([count] if count < 128 else (count + 0x8000).to_bytes(2, "big"))
    out.append(0)
    bits = width = 0

    def put(value, n):
        nonlocal bits, width
        bits |= value << width
        width += n
        while width >= 8:
            out.append(bits & 255)
            bits >>= 8
            width -= 8

    def put_length(value, code, bases):
        put(value - bases[code], (bases[code + 1] - bases[code]).bit_length() - 1)

    # Zstd reads backwards. The last sequence has no state updates, so
    # choose its states using an arbitrary successor and omit those bits.
    ll = of = ml = 0
    for i, (length, offset, match) in enumerate(reversed(sequences)):
        lit_code = bisect_right(_LL_BASE, length) - 1
        match_code = bisect_right(_ML_BASE, match) - 1
        offset_code = offset.bit_length() - 1
        ll, lit_bits, lit_width = _LL[lit_code][ll]
        ml, match_bits, match_width = _ML[match_code][ml]
        of, offset_bits, offset_width = _OF[offset_code][of]
        if i:
            put(offset_bits, offset_width)
            put(match_bits, match_width)
            put(lit_bits, lit_width)
        put_length(length, lit_code, _LL_BASE)
        put_length(match, match_code, _ML_BASE)
        put(offset - (1 << offset_code), offset_code)
    put(ml, 6)
    put(of, 5)
    put(ll, 6)
    out.append(bits | (1 << width))  # end marker
    return bytes(out)


def _literals(data, rle=False):
    n = len(data)
    if n < 32:
        header = bytes([(n << 3) | rle])
    elif n < 4096:
        header = ((n << 4) | 4 | rle).to_bytes(2, "little")
    else:
        header = ((n << 4) | 12 | rle).to_bytes(3, "little")
    return header + (data[:1] if rle else data)


def _compressed(block):
    if block == block[:1] * len(block):
        return _literals(block, rle=True) + b"\x00"

    latest = {}
    literals = bytearray()
    sequences = []
    anchor = pos = 0
    while pos + 5 <= len(block):
        key = block[pos:pos + 5]
        prev = latest.get(key)
        latest[key] = pos
        if prev is None:
            pos += 1
            continue
        distance = pos - prev
        end = pos + 5
        while end < len(block) and block[end] == block[end - distance]:
            end += 1
        literals.extend(block[anchor:pos])
        # Explicit distances skip the three repeat-offset codes.
        sequences.append((pos - anchor, distance + 3, end - pos))
        anchor = pos = end
    literals.extend(block[anchor:])
    return _literals(literals) + _sequences(sequences)


def encode_program(program: bytes, *, plan=None):
    """Return a shorter program item or None. Check witness budgets separately."""
    size = len(program)
    if not 1 <= size <= LIMIT:
        return None
    if plan is not None and plan.size != size:
        raise ValueError("wrong program length for page plan")
    item = bytearray(ZSTD + compact_size(size))
    if size <= WHOLE_LIMIT:
        item.extend(_compressed(program))
    else:
        # Independent pages never need older slots for matches, so any
        # schedule that works for execution alone still works here.
        choices = (plan if plan is not None else PagePlan(size)).encode()
        if choices is None:
            return None
        item.extend(choices)
        for pos in range(0, size, PAGE_BYTES):
            page = program[pos:pos + PAGE_BYTES]
            body = _compressed(page)
            kind = 2
            if len(body) >= len(page):
                body, kind = page, 0
            last = pos + len(page) == size
            item.extend(((len(body) << 3) | (kind << 1) | last).to_bytes(3, "little"))
            item.extend(body)
    return bytes(item) if len(item) < size else None
