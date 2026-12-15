"""Offline match search and iterated Huffman-cost parsing for ForHALF."""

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
    prices = bytearray(literals[:256])
    prices.extend(pack("=36I", *wire.LENGTH_BASE))
    for mode in range(4):
        for slot, extra in enumerate(wire.LENGTH_BITS):
            prices.append(literals[256 + mode * 36 + slot] + extra)
    absolute = bytearray(len(data) + 1)
    for symbol, (start, extra) in enumerate(zip(wire.DISTANCE_BASE, wire.DISTANCE_BITS)):
        if start >= len(absolute):
            break
        end = min(start + (1 << extra), len(absolute))
        absolute[start:end] = bytes([distances[symbol] + extra]) * (end - start)
    prices.extend(absolute)
    result = subprocess.run([str(parser)], input=pack("=I", len(data)) + prices + data,
                            stdout=subprocess.PIPE, check=True)
    return [value if length == 1 else (length, value)
            for length, value in iter_unpack("=II", result.stdout)]


def encode(data, parser=None):
    if len(data) > wire.MAX_OUTPUT:
        raise ValueError("input exceeds the ForHALF output limit")
    if parser is None:
        with TemporaryDirectory(prefix="ladder-parse-") as directory:
            return encode(data, build_parser(directory))

    # Start with fixed exploratory prices for all symbols. The next three
    # parses use the tree induced by the preceding parse. A bounded hash
    # search and one surviving recent-distance history per byte keep the
    # search practical; candidate selection is an encoder heuristic.
    widths = ([8] * 256 + [7] * (wire.LITERAL_COUNT - 256), [5] * wire.DISTANCE_COUNT)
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
