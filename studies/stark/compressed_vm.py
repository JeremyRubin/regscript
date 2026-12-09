"""Bounded LZ4-block framing for the private compressed RegScript leaf."""
import ctypes as c
import ctypes.util
from pathlib import Path
import subprocess

from inline_repeat import MAX_BLOCK_WEIGHT
from script_vm import ScriptFailure


COMPRESSED_LEAF_VERSION = 0xEC
WORK_PER_WITNESS_BYTE = 4


def pack(program):
    """Wallet-side encoding. The verifier only implements the block decoder."""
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
    if not 1 <= len(program) <= MAX_BLOCK_WEIGHT:
        raise ValueError("program outside the expanded size limit")
    buffer = c.create_string_buffer(len(program) + len(program) // 255 + 16)
    length = encoder(program, buffer, len(program), len(buffer), 12)
    if length <= 0:
        raise ValueError("could not encode program")
    return len(program).to_bytes(4, "little") + buffer.raw[:length]


def unpack(encoded, budget):
    """Decode exactly one declared program and return the charged work."""
    if len(encoded) < 5:
        raise ScriptFailure("missing compressed program header")
    size = int.from_bytes(encoded[:4], "little")
    if not 1 <= size <= MAX_BLOCK_WEIGHT:
        raise ScriptFailure("expanded program exceeds size limit")
    work = (len(encoded) + 7) // 8 + (size + 7) // 8
    if work > budget:
        raise ScriptFailure("compressed program exceeds work budget")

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
        match = 4 + read_length(token & 15)
        if not 1 <= distance <= written or match > size - written:
            raise ScriptFailure("match exceeds compressed program bounds")
        for index in range(written, written + match):
            output[index] = output[index - distance]
        written += match
    raise ScriptFailure("compressed program has no final literal token")
