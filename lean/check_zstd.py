"""Compare the executable Lean and C decoders on complete compact Zstd items.

Run python3 lean/check_zstd.py with Python 3.14 (compression.zstd), a C11
compiler and Lake. One buffered runner checks the size query, acceptance,
every decoded byte and each P2 match lifetime at a fixed physical witness
size of 4,000,000. The corpus includes published examples, prefixes and
bit flips, entropy-coded signed fixtures from the relay and standalone
encoders, and P2 slot replacement.
The stock decoder checks reconstructed frames on encoder outputs only.
"""

from compression.zstd import decompress
import ctypes as C
import json
from pathlib import Path
import subprocess
import sys

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent
sys.path.insert(0, str(ROOT / "demo"))

import basic_zstd
import compact_zstd as compact
from p2mr_transport import LIMIT, decode_program, encode_program
from script_vm import ScriptFailure


def variants(name, item):
    # Every strict prefix of these resident items is incomplete. A bit
    # flip may produce another valid item, so compare its output as well.
    for cut in range(len(item)):
        yield f"{name}-cut-{cut}", item[:cut], None
    for bit in range(8 * len(item)):
        changed = bytearray(item)
        changed[bit // 8] ^= 1 << (bit % 8)
        yield f"{name}-flip-{bit}", bytes(changed), ...


def encoded(name, encoder, program):
    item = encoder(program)
    if item is None or decompress(compact.restore(item[1:])) != program:
        raise ValueError(f"{name} did not round-trip through stock Zstd")
    return name, item, program


def cases():
    four = "660003801001000100010004040401015406001401"
    for name, hex_item, expected in (
        ("overlap", "04 29 18767e5101007b1c16", b"\x76\x7e" * 20 + b"\x51"),
        ("rle", "04 10 816100", b"a" * 16),
        ("long-zero", "04 10 81618000", None),
        ("long-one", "04 13 816180015410000002", b"a" * 19),
        ("huffman", "04 10 024101801f55550100", b"\x00\x01" * 8),
        ("empty-fourth", "04 1d " + four, bytes(29)),
        # 32,768 sequences with no entropy bits fill the resident limit.
        ("zero-bit-three-byte-count", "04 fe00000200 0d0008 61 ff0001 54 010000 01",
         b"a" * 131072),
        ("nonminimal", "04 fd1000 816100", None),
        ("trailing", "04 10 81610000", None),
        ("selector", "05 10 816100", None),
    ):
        item = bytes.fromhex(hex_item)
        yield name, item, expected
        if name in ("overlap", "huffman", "empty-fourth"):
            yield from variants(name, item)

    # libzstd 1.5.7 emits one and four Huffman streams, FSE-coded
    # weights and custom sequence tables across these signed fixtures.
    for name in ("wct-fast", "ring", "yukon-graph"):
        record = json.loads((ROOT / f"demo/vectors/deque/{name}.json").read_bytes())
        program = bytes.fromhex(record["program"])
        yield encoded(f"{name}-basic", basic_zstd.encode_program, program)
        stock = encoded(f"{name}-relay", encode_program, program)
        yield stock
        if name == "wct-fast":
            _, item, _ = stock
            for pos in range(0, len(item), 7):
                changed = bytearray(item)
                changed[pos] ^= 0x80
                yield f"{name}-flip-byte-{pos}", bytes(changed), ...
                yield f"{name}-cut-{pos}", item[:pos], ...

    # Page 63 supplies the final match in the published P2 item. Only
    # the standalone encoder's page-local matches allow evicting it.
    program = b"AB" * 65541
    stock = encoded("p2-relay", encode_program, program)
    basic = encoded("p2-basic", basic_zstd.encode_program, program)
    yield stock
    yield basic
    _, item, _ = stock
    yield "p2-evict-62", item[:6] + b"\x3e" + item[7:], program
    yield "p2-evict-63", item[:6] + b"\x3f" + item[7:], None
    yield "p2-padding", item[:6] + b"\x40" + item[7:], None
    yield "p2-no-schedule", item[:6], None
    yield "p2-short-header", item[:9], None
    yield "p2-short-final", item[:-1], None
    _, item, _ = basic
    yield "p2-local-evict-63", item[:6] + b"\x3f" + item[7:], program

    # Choices 0, 1, 49. Page 66's six-bit slot starts at bit 12.
    # Reading only the low byte gives 1, evicting page 65 during a match.
    program = b"AB" * (67 * compact.PAGE_BYTES // 2)
    blocks = (bytes.fromhex("5400001041420100fb3fde6101 3c0000000100fd1f7f81")
              + bytes.fromhex("3c0000000100fd9f0740") * 6
              + bytes.fromhex("3d0000000100fdd70320"))
    prefix = bytes.fromhex("04 fe00180200")
    yield "p2-slot-spans-bytes", prefix + bytes.fromhex("401003") + blocks, program
    yield "p2-slot-evicts-source", prefix + bytes.fromhex("401000") + blocks, None

    # Reuse the Huffman tree and all three sequence tables after eight
    # run-length blocks. Swapping the compressed blocks would require
    # inheriting tables from the previous item.
    prefix = bytes.fromhex("04 fe3a000200 00")
    middle = bytes.fromhex("02000261") * 8
    repeat = "6780020100010001000404040101fc01"
    first = prefix + bytes.fromhex("ac0000" + four) + middle + bytes.fromhex("850000" + repeat)
    second = prefix + bytes.fromhex("840000" + repeat) + middle + bytes.fromhex("ad0000" + four)
    yield "p2-reuse-tables", first, bytes(29) + b"a" * 131072 + bytes(29)
    yield "p2-missing-tables", second, None


def inspect_body(item):
    if item[:1] != b"\x04":
        return 0, "-"
    body = item[1:]
    size = compact.decoded_size(body)
    if size <= compact.WHOLE_LIMIT:
        return size, "-"
    pages = (size + compact.PAGE_BYTES - 1) // compact.PAGE_BYTES
    last = (C.c_uint16 * pages)()
    slots = C.create_string_buffer(compact.WHOLE_LIMIT)
    if not compact._native().z16_plan(compact._Workspace(), body, len(body), slots, size, last):
        return size, "-"
    return size, ",".join(map(str, last))


def reference():
    for name, item, expected in cases():
        try:
            decoded = decode_program(item, LIMIT)
        except ScriptFailure:
            decoded = None
        if expected is not ... and decoded != expected:
            raise ValueError(f"C decoder disagrees with {name}")
        size, plan = inspect_body(item)
        if size > compact.WHOLE_LIMIT and (decoded is None) != (plan == "-"):
            raise ValueError(f"C planner and decoder disagree on {name}")
        yield name, item, ("-" if decoded is None else decoded.hex(), str(size), plan)


def main():
    tests = list(reference())
    result = subprocess.run(["lake", "exe", "zstd_check"], cwd=LEAN, check=True,
                            input="".join(item.hex() + "\n" for _, item, _ in tests),
                            stdout=subprocess.PIPE, text=True)
    lines = [tuple(line.split()) for line in result.stdout.splitlines()]
    if len(lines) != len(tests):
        raise ValueError(f"Lean returned {len(lines)} results for {len(tests)} items")
    for (name, item, expected), actual in zip(tests, lines, strict=True):
        for field, c, lean in zip(("output", "size", "plan"), expected, actual, strict=True):
            if c != lean:
                raise ValueError(f"Lean disagrees with C on {name} {field} (item {item.hex()})")
    accepted = sum(output != "-" for output, _, _ in lines)
    planned = sum(plan != "-" for _, _, plan in lines)
    print(f"Lean and C agree on {accepted} decoded outputs, {len(lines) - accepted} rejections, "
          f"{len(lines)} size checks and {planned} P2 lifetime tables.")


if __name__ == "__main__":
    main()
