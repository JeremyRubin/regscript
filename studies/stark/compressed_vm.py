"""Bounded literal and match framing for the private compressed RegScript leaf."""
import ctypes as c
import ctypes.util
from pathlib import Path
import subprocess

from inline_repeat import MAX_BLOCK_WEIGHT
from script_vm import ScriptFailure


COMPRESSED_LEAF_VERSION = 0xEC
COPY_LEAF_VERSION = 0xEE
WORK_PER_WITNESS_BYTE = 4
SHORT_DISTANCE = 65535
COPY_RECORD = 0x8000
MAX_RUN = COPY_RECORD - 1


def pack(program, *, long_matches=False, copy_records=False):
    """Wallet-side encoding. The verifier only implements the block decoder."""
    if not 1 <= len(program) <= MAX_BLOCK_WEIGHT:
        raise ValueError("program outside the expanded size limit")
    if copy_records:
        return pack_copy_records(program)
    if long_matches:
        return pack_long_matches(program)
    library = ctypes.util.find_library("lz4")
    if library is None:
        directory = Path(subprocess.check_output(["pkg-config", "--variable=libdir", "liblz4"], text=True).strip())
        shared = [directory / name for name in ("liblz4.dylib", "liblz4.so")]
        library = next((str(path) for path in shared if path.is_file()), None)
        if library is None:
            raise ValueError("liblz4 shared library not found")
    encoder = c.CDLL(library).LZ4_compress_HC
    encoder.argtypes = (c.c_char_p, c.c_void_p, c.c_int, c.c_int, c.c_int)
    encoder.restype = c.c_int
    buffer = c.create_string_buffer(len(program) + len(program) // 255 + 16)
    length = encoder(program, buffer, len(program), len(buffer), 12)
    if length <= 0:
        raise ValueError("could not encode program")
    return len(program).to_bytes(4, "little") + buffer.raw[:length]


def pack_long_matches(program):
    """Extend the same token format with a 24-bit match distance."""
    output = bytearray(len(program).to_bytes(4, "little"))

    def append_length(size):
        if size >= 15:
            runs, tail = divmod(size - 15, 255)
            output.extend(b"\xff" * runs)
            output.append(tail)

    for literal, distance, match in match_runs(program):
        output.append((min(15, len(literal)) << 4) | min(15, max(0, match - 4)))
        append_length(len(literal))
        output.extend(literal)
        if match:
            if distance <= SHORT_DISTANCE:
                output.extend(distance.to_bytes(2, "little"))
            else:
                output.extend(bytes(2) + distance.to_bytes(3, "little"))
            append_length(match - 4)
    return bytes(output)


def pack_copy_records(program):
    output = bytearray(len(program).to_bytes(4, "little"))
    for literal, distance, match in match_runs(program):
        for offset in range(0, len(literal), MAX_RUN):
            data = literal[offset:offset + MAX_RUN]
            output.extend(len(data).to_bytes(2, "little"))
            output.extend(data)
        for offset in range(0, match, MAX_RUN):
            count = COPY_RECORD | min(MAX_RUN, match - offset)
            output.extend(count.to_bytes(2, "little"))
            output.extend(distance.to_bytes(3, "little"))
    return bytes(output)


def match_runs(program):
    """Yield literal bytes and the back-reference that follows them."""
    prefix_size = 8
    latest = {}
    previous_window = {}
    earliest = {}

    def remember(offset):
        key = program[offset:offset + prefix_size]
        previous = latest.get(key)
        if previous is not None and previous // 32768 != offset // 32768:
            previous_window[key] = previous
        latest[key] = offset
        earliest.setdefault(key, offset)

    def match_size(offset, source):
        # Locate the longest equal range with exponentially growing slices,
        # then find the first mismatch inside the final slice.
        limit = len(program) - offset
        length = stride = prefix_size
        while length + stride <= limit and (
            program[offset + length:offset + length + stride]
            == program[source + length:source + length + stride]
        ):
            length += stride
            stride *= 2
        right = min(limit, length + stride - 1)
        while length < right:
            middle = (length + right + 1) // 2
            if program[offset:offset + middle] == program[source:source + middle]:
                length = middle
            else:
                right = middle - 1
        return length

    literal_start = cursor = 0
    while cursor + prefix_size <= len(program):
        key = program[cursor:cursor + prefix_size]
        candidates = (latest.get(key), previous_window.get(key), earliest.get(key))
        matches = ((match_size(cursor, source), source) for source in candidates if source is not None)
        match, source = max(matches, default=(0, 0))
        if not match:
            remember(cursor)
            cursor += 1
            continue

        yield program[literal_start:cursor], cursor - source, match
        end = cursor + match
        for offset in range(cursor, end):
            remember(offset)
        cursor = literal_start = end

    yield program[literal_start:], 0, 0


def unpack(encoded, budget, *, copy_records=False):
    """Decode exactly one declared program and return the charged work."""
    if len(encoded) < 5:
        raise ScriptFailure("missing compressed program header")
    size = int.from_bytes(encoded[:4], "little")
    if not 1 <= size <= MAX_BLOCK_WEIGHT:
        raise ScriptFailure("expanded program exceeds size limit")
    work = (len(encoded) + 7) // 8 + (size + 7) // 8
    if work > budget:
        raise ScriptFailure("compressed program exceeds work budget")

    if copy_records:
        return unpack_copy_records(encoded, size, budget, work)

    output = bytearray(size)
    cursor = 4
    written = 0

    def read_byte():
        nonlocal cursor
        if cursor == len(encoded):
            raise ScriptFailure("truncated compressed program")
        value = encoded[cursor]
        cursor += 1
        return value

    def read_length(value):
        if value == 15:
            extra = 255
            while extra == 255:
                extra = read_byte()
                value += extra
                if value > size:
                    raise ScriptFailure("compressed run exceeds expanded size")
        return value

    while cursor < len(encoded):
        work += 1
        if work > budget:
            raise ScriptFailure("compressed program exceeds work budget")
        token = read_byte()
        literal = read_length(token >> 4)
        if literal > min(size - written, len(encoded) - cursor):
            raise ScriptFailure("literal exceeds compressed program bounds")
        output[written:written + literal] = encoded[cursor:cursor + literal]
        written += literal
        cursor += literal
        if cursor == len(encoded):
            if token & 15 or written != size:
                raise ScriptFailure("compressed program has a wrong final length")
            return bytes(output), work

        distance = read_byte() | (read_byte() << 8)
        if distance == 0:
            distance = read_byte() | (read_byte() << 8) | (read_byte() << 16)
            if distance <= SHORT_DISTANCE:
                raise ScriptFailure("nonminimal long match distance")
        match = 4 + read_length(token & 15)
        if not 1 <= distance <= written or match > size - written:
            raise ScriptFailure("match exceeds compressed program bounds")
        for index in range(written, written + match):
            output[index] = output[index - distance]
        written += match
    raise ScriptFailure("compressed program has no final literal token")


def unpack_copy_records(encoded, size, budget, work):
    output = bytearray(size)
    cursor = 4
    written = 0
    while cursor < len(encoded):
        work += 1
        if work > budget:
            raise ScriptFailure("compressed program exceeds work budget")
        if len(encoded) - cursor < 2:
            raise ScriptFailure("truncated copy record header")
        word = int.from_bytes(encoded[cursor:cursor + 2], "little")
        cursor += 2
        count = word & MAX_RUN
        end = written + count
        if not count or end > size:
            raise ScriptFailure("record exceeds expanded program bounds")
        if word & COPY_RECORD:
            if len(encoded) - cursor < 3:
                raise ScriptFailure("truncated copy distance")
            distance = int.from_bytes(encoded[cursor:cursor + 3], "little")
            cursor += 3
            if not 1 <= distance <= written:
                raise ScriptFailure("copy exceeds expanded program bounds")
            for index in range(written, end):
                output[index] = output[index - distance]
        else:
            if len(encoded) - cursor < count:
                raise ScriptFailure("truncated literal record")
            output[written:end] = encoded[cursor:cursor + count]
            cursor += count
        written = end
    if written != size:
        raise ScriptFailure("compressed program has a wrong final length")
    return bytes(output), work
