"""Experiment with up to 16 local literal macros around a repeat stream.

Byte zero gives the dictionary size. Each entry is a one-byte length and
literal bytes, without nesting. In the remaining stream, F0..FF index the
local dictionary and EF escapes the following literal byte. All dictionary
bytes are transmitted and counted. The builder is a greedy size experiment.
"""

from collections import Counter

ESCAPE = 0xEF
FIRST_CALL = 0xF0


def encode_macros(data: bytes) -> bytes:
    # Each element is an unencoded literal run (bytes) or a chosen call (int).
    stream = [data]
    dictionary = []
    for slot in range(16):
        # Sample repeated 3-byte starts, then measure longer candidates.
        seeds = Counter(run[i:i + 3] for run in stream if isinstance(run, bytes)
                        for i in range(len(run) - 2))
        frequent = {seed for seed, freq in seeds.most_common(128) if freq >= 2}
        if not frequent:
            break
        best, saving = b"", 0
        for size in (3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96):
            phrases = Counter(run[i:i + size] for run in stream if isinstance(run, bytes)
                              for i in range(len(run) - size + 1)
                              if run[i:i + 3] in frequent)
            for phrase, count in phrases.most_common(24):
                gain = count * (size - 1) - size - 1
                if gain > saving:
                    # Reject overlapping matches which the encoder cannot use.
                    n = sum(run.count(phrase) for run in stream if isinstance(run, bytes))
                    gain = n * (size - 1) - size - 1
                    if gain > saving:
                        best, saving = phrase, gain
        if not best:
            break
        dictionary.append(best)
        replaced = []
        for run in stream:
            if isinstance(run, int):
                replaced.append(run)
                continue
            pieces = run.split(best)
            for i, piece in enumerate(pieces):
                if i:
                    replaced.append(slot)
                if piece:
                    replaced.append(piece)
        stream = replaced
    out = bytearray([len(dictionary)])
    for entry in dictionary:
        out.append(len(entry))
        out.extend(entry)
    for run in stream:
        if isinstance(run, int):
            out.append(FIRST_CALL + run)
        else:
            for byte in run:
                if byte >= ESCAPE:
                    out.append(ESCAPE)
                out.append(byte)
    return bytes(out)


def decode_macros(data: bytes, *, limit: int) -> bytes:
    if not data or data[0] > 16:
        raise ValueError("bad macro count")
    pos = 1
    dictionary = []
    for _ in range(data[0]):
        if pos >= len(data):
            raise ValueError("missing macro size")
        length = data[pos]
        pos += 1
        if length == 0 or pos + length > len(data):
            raise ValueError("invalid macro length")
        dictionary.append(data[pos:pos + length])
        pos += length
    out = bytearray()
    while pos < len(data):
        token = data[pos]
        pos += 1
        if token < ESCAPE:
            fragment = bytes([token])
        elif token == ESCAPE:
            if pos == len(data):
                raise ValueError("truncated literal")
            fragment = data[pos:pos + 1]
            pos += 1
        else:
            slot = token - FIRST_CALL
            if slot >= len(dictionary):
                raise ValueError("undefined macro")
            fragment = dictionary[slot]
        if len(fragment) > limit - len(out):
            raise ValueError("macro output exceeds limit")
        out.extend(fragment)
    return bytes(out)
