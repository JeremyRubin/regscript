"""Size experiment for a self-contained compressed leaf with prior-byte copies.

This encoder operates on expanded Script. It includes its entire dictionary
in the leaf. A token below 128 carries 1..128 literal bytes. A higher token
copies 3..66 bytes from the decoded prefix; bit 6 selects a one- or two-byte
little-endian distance minus one. Overlap is allowed (distance 1 is a run).
The encoder is greedy. Only the decoder defines the hypothetical wire format.
"""

from collections import defaultdict, deque


def encode_copy(script: bytes) -> bytes:
    positions = defaultdict(lambda: deque(maxlen=24))
    output = bytearray()
    pending = bytearray()

    def flush() -> None:
        if pending:
            output.append(len(pending) - 1)
            output.extend(pending)
            pending.clear()

    pos = 0
    while pos < len(script):
        length, distance, score = 0, 0, 0
        key = script[pos:pos + 3]
        limit = min(66, len(script) - pos)
        if limit >= 3:
            for prior in reversed(positions[key]):
                back = pos - prior
                if back > 65536:
                    break
                size = 3
                while size < limit and script[prior + size] == script[pos + size]:
                    size += 1
                saving = size - (2 if back <= 256 else 3)
                if saving > score:
                    length, distance, score = size, back, saving
                if size == limit:
                    break
        if length:
            flush()
            width = 1 if distance <= 256 else 2
            output.append((128 if width == 1 else 192) + length - 3)
            output.extend((distance - 1).to_bytes(width, "little"))
        else:
            length = 1
            pending.append(script[pos])
            if len(pending) == 128:
                flush()
        for start in range(pos, pos + length):
            positions[script[start:start + 3]].append(start)
        pos += length
    flush()
    return bytes(output)


def decode_copy(data: bytes, *, limit: int) -> bytes:
    """Expand under an explicit byte cap, checking each token before copying."""
    output = bytearray()
    pos = 0
    while pos < len(data):
        tag = data[pos]
        pos += 1
        size = 1 + tag if tag < 128 else 3 + (tag & 63)
        if size > limit - len(output):
            raise ValueError("local copy exceeds expansion limit")
        if tag < 128:
            if pos + size > len(data):
                raise ValueError("truncated literal")
            output.extend(data[pos:pos + size])
            pos += size
        else:
            width = 1 if tag < 192 else 2
            if pos + width > len(data):
                raise ValueError("truncated distance")
            distance = int.from_bytes(data[pos:pos + width], "little") + 1
            pos += width
            if distance > len(output):
                raise ValueError("copy starts before decoded prefix")
            for _ in range(size):
                output.append(output[-distance])
    return bytes(output)
