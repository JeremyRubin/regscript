"""Runnable OP_DECOMPRESS frame reader with one reusable decode buffer."""

PROGRAM_LIMIT = 4_000_000
RAW = 1 << 31


def decode_block_into(payload, output, debit):
    cursor = written = 0
    matched = False

    def read_byte():
        nonlocal cursor
        if cursor == len(payload):
            raise ValueError("truncated LZ4 sequence")
        value = payload[cursor]
        cursor += 1
        return value

    def read_length(code, base, room):
        length = base + code
        if length > room:
            raise ValueError("LZ4 output overrun")
        if code == 15:
            while True:
                extra = read_byte()
                length += extra
                if length > room:
                    raise ValueError("LZ4 output overrun")
                if extra != 255:
                    break
        return length

    while cursor < len(payload):
        debit(1)
        token = read_byte()
        length = read_length(token >> 4, 0, len(output) - written)
        if length > len(payload) - cursor:
            raise ValueError("truncated LZ4 literals")
        output[written:written + length] = payload[cursor:cursor + length]
        written += length
        cursor += length
        if cursor == len(payload):
            if written != len(output) or (matched and length < 5):
                raise ValueError("invalid final LZ4 literals")
            return

        room = len(output) - written
        if room < 12:
            raise ValueError("LZ4 match starts too close to the end")
        distance = read_byte() | (read_byte() << 8)
        if not 1 <= distance <= min(16_384, written):
            raise ValueError("invalid LZ4 distance")
        length = read_length(token & 15, 4, room - 5)
        for position in range(written, written + length):
            output[position] = output[position - distance]
        written += length
        matched = True
    raise ValueError("missing final LZ4 literal sequence")


class FrameReader:
    """Read an authenticated envelope with a work balance supplied by the caller."""

    def __init__(self, program: bytes, work: int):
        if not 6 <= len(program) <= PROGRAM_LIMIT or program[0] != 0xf4:
            raise ValueError("invalid OP_DECOMPRESS envelope")
        self.size = int.from_bytes(program[1:5], "little")
        self.shift = program[5]
        if self.size > PROGRAM_LIMIT or self.shift not in (14, 15, 16):
            raise ValueError("invalid decoded size or frame exponent")
        self.capacity = 1 << self.shift
        self.remaining = work
        self.records = []
        self.resident_index = None
        self.scratch = memoryview(bytearray(self.capacity))
        witness = memoryview(program)
        cursor = 6
        for start in range(0, self.size, self.capacity):
            self.debit(1)
            if len(witness) - cursor < 4:
                raise ValueError("truncated frame record")
            word = int.from_bytes(witness[cursor:cursor + 4], "little")
            cursor += 4
            raw = bool(word & RAW)
            encoded = word & (RAW - 1)
            decoded = min(self.capacity, self.size - start)
            if not 0 < encoded <= len(witness) - cursor or (raw and encoded != decoded):
                raise ValueError("invalid frame length")
            self.records.append((witness[cursor:cursor + encoded], raw, decoded))
            cursor += encoded
        if cursor != len(witness):
            raise ValueError("trailing bytes after final frame")

    def debit(self, amount):
        if amount > self.remaining:
            raise ValueError("decompression work exhausted")
        self.remaining -= amount

    def frame_at(self, pc):
        """Return a borrowed frame and offset. Consume the view before the next fetch."""
        if not 0 <= pc < self.size:
            raise ValueError("offset outside decoded program")
        index = pc >> self.shift
        if index != self.resident_index:
            payload, raw, decoded = self.records[index]
            self.resident_index = None
            if raw:
                self.resident = payload
            else:
                self.debit((len(payload) + 7) // 8 + (decoded + 7) // 8)
                target = self.scratch[:decoded]
                decode_block_into(payload, target, self.debit)
                self.resident = target
            self.resident_index = index
        return self.resident, pc - (index << self.shift)


def demo_program():
    frame_size = 1 << 14
    # One literal, a distance-one match of frame_size - 6 bytes, five final literals.
    runs, tail = divmod(frame_size - 6 - 19, 255)
    compressed = b"\x1fA\x01\x00" + b"\xff" * runs + bytes([tail]) + b"\x50AAAAA"
    return (b"\xf4" + (frame_size + 1).to_bytes(4, "little") + b"\x0e"
            + len(compressed).to_bytes(4, "little") + compressed
            + (RAW | 1).to_bytes(4, "little") + b"B")


if __name__ == "__main__":
    reader = FrameReader(demo_program(), work=5_000)
    print(f"Indexing charged {5_000 - reader.remaining} work units.")
    for label, pc in (("first read", 0), ("cache hit", 1), ("raw frame", 16_384), ("rewind", 0)):
        before = reader.remaining
        frame, offset = reader.frame_at(pc)
        print(f"{label}: {chr(frame[offset])}, {before - reader.remaining} work units")
