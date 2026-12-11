"""Hash a grammar program in decoded order with bounded output storage."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path


def decode(item, write):
    """Deliver chunks to write. Use the result only after complete success."""
    if len(item) < 5 or item[0] != 2:
        raise ValueError("expected a grammar envelope")
    size = int.from_bytes(item[1:5], "little")
    if not 1 <= size <= 4_000_000:
        raise ValueError("decoded length outside the study limit")
    bit = 40
    rules = []

    def read(width):
        nonlocal bit
        if bit + width > len(item) * 8:
            raise ValueError("truncated grammar")
        value = 0
        for _ in range(width):
            value = 2 * value + ((item[bit // 8] >> (7 - bit % 8)) & 1)
            bit += 1
        return value

    def node(depth):
        if read(1) == 0:
            count = len(rules)
            if not count:
                raise ValueError("reference before first rule")
            index = read((count - 1).bit_length())
            if index >= count:
                raise ValueError("undefined rule")
            return 256 + index
        if read(1) == 0:
            return read(8)
        if depth == 48 or len(rules) + depth >= 16_384:
            raise ValueError("too many open or completed rules")
        left = node(depth + 1)
        right = node(depth + 1)
        height = 1 + max(rules[s - 256][2] if s >= 256 else 0 for s in (left, right))
        if height > 48:
            raise ValueError("expanded rule exceeds height limit")
        symbol = 256 + len(rules)
        rules.append((left, right, height))
        return symbol

    chunk = bytearray()
    produced = 0
    while produced < size:
        pending = [node(0)]
        while pending:
            symbol = pending.pop()
            if symbol >= 256:
                left, right, _ = rules[symbol - 256]
                pending.extend((right, left))
            else:
                if produced == size:
                    raise ValueError("rule exceeds declared output")
                chunk.append(symbol)
                produced += 1
                if len(chunk) == 4096:
                    write(bytes(chunk))
                    chunk.clear()
    if (bit + 7) // 8 != len(item) or read(-bit % 8):
        raise ValueError("trailing data or nonzero padding")
    if chunk:
        write(bytes(chunk))
    return len(rules)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("item", type=Path)
    digest = sha256()
    count = decode(parser.parse_args().item.read_bytes(), digest.update)
    print(f"{digest.hexdigest()}  ({count} rules)")
