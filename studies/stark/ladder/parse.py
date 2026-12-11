"""Offline match search and iterated Huffman-cost parsing for the 4h reconstruction."""

import os
from pathlib import Path
import shlex
from struct import iter_unpack, pack
import subprocess
from tempfile import TemporaryDirectory

from . import wire


def build_parser(directory):
    parser = Path(directory) / "ladder-parse"
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    subprocess.run([*compiler, "-std=c++17", "-O2", str(Path(__file__).with_suffix(".cpp")),
                    "-o", str(parser)], check=True)
    return parser


def parse(data, parser, literal_widths, distance_widths):
    # An unused symbol can enter the next tree. Give it a finite exploratory
    # price; the chosen token stream is always emitted with its actual tree.
    literals = [width or 15 for width in literal_widths]
    distances = [width or 15 for width in distance_widths]
    lengths = bytearray(259)
    for length in range(3, len(lengths)):
        symbol, extra = wire.length_code(length)
        lengths[length] = literals[symbol] + extra
    absolute = bytearray(len(data) + 1)
    start = 1
    while start < len(absolute):
        symbol, extra = wire.distance_code(start)
        end = min(start + (1 << extra), len(absolute))
        absolute[start:end] = bytes([distances[symbol] + extra]) * (end - start)
        start = end
    prices = bytes(literals[:256]) + lengths + bytes(distances[:3]) + absolute
    result = subprocess.run([str(parser)], input=pack("=I", len(data)) + prices + data,
                            stdout=subprocess.PIPE, check=True)
    return [value if length == 1 else (length, value)
            for length, value in iter_unpack("=II", result.stdout)]


def encode(data, parser=None):
    if len(data) > wire.MAX_OUTPUT:
        raise ValueError("input exceeds the reconstruction's output limit")
    if parser is None:
        with TemporaryDirectory(prefix="ladder-parse-") as directory:
            return encode(data, build_parser(directory))

    # Start from DEFLATE's fixed literal/length prices. The next three
    # parses use the tree induced by the preceding parse. A bounded hash
    # search and one surviving recent-distance history per byte keep the
    # search practical; candidate selection is an encoder heuristic.
    widths = ([8] * 144 + [9] * 112 + [7] * 24 + [8] * 6,
              [2, 3, 3] + [5] * (wire.DISTANCE_COUNT - 3))
    best = None
    for _ in range(4):
        tokens = parse(data, parser, *widths)
        candidate = wire.encode_tokens(len(data), tokens)
        if best is None or len(candidate) < len(best):
            best = candidate
        updated = wire.code_lengths(tokens)
        if widths == updated:
            break
        widths = updated
    return best
