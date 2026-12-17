"""Raw-first P2MR authentication with 4HALF and 4HALF-F16."""

from itertools import pairwise
from pathlib import Path
from struct import iter_unpack
import sys
from tempfile import TemporaryDirectory

from script_vm import ScriptFailure, p2mr_root, valid_control_size

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from studies.stark.ladder import parse, wire


FOUR_H = b"\x04"
FOUR_H_F16 = b"\x05"
FRAME_BYTES = 16 * 1024
WHOLE_LIMIT = 128 * 1024


def decoded_size(item, physical_size):
    """Check either codec header before allocation. P2MR selects the codec separately."""
    if not len(item) <= physical_size <= wire.MAX_OUTPUT:
        raise ScriptFailure("invalid physical witness size")
    if len(item) < 4 or item[:1] not in (FOUR_H, FOUR_H_F16):
        raise ScriptFailure("unknown or truncated P2MR program encoding")
    size = int.from_bytes(item[1:4], "little")
    if item[:1] == FOUR_H:
        size &= 0x3fffff
    if size > min(wire.MAX_OUTPUT, 16 * physical_size):
        raise ScriptFailure("P2MR program expansion limit")
    return size


def _frame_offsets(item, size):
    """Check the complete table of offset deltas before expanding a frame."""
    count = (size + FRAME_BYTES - 1) // FRAME_BYTES
    base = 4 + 2 * count
    if base > len(item):
        raise ScriptFailure("truncated 4HALF-F16 table")
    offsets = [base]
    for i, (length,) in enumerate(iter_unpack("<H", item[4:base])):
        if not 1 <= length <= min(FRAME_BYTES, size - i * FRAME_BYTES):
            raise ScriptFailure("invalid 4HALF-F16 record length")
        offsets.append(offsets[-1] + length)
    if offsets[-1] != len(item):
        raise ScriptFailure("4HALF-F16 table does not cover payloads")
    return offsets


def _decode_f16(item, size, physical_size, decode):
    offsets = _frame_offsets(item, size)
    output = bytearray()
    for i, (start, end) in enumerate(pairwise(offsets)):
        expected = min(FRAME_BYTES, size - i * FRAME_BYTES)
        payload = item[start:end]
        if len(payload) == expected:
            output.extend(payload)
        else:
            if payload[:1] != FOUR_H or decoded_size(payload, physical_size) != expected:
                raise ScriptFailure("invalid inner 4HALF header")
            output.extend(decode(payload[1:]))
    return bytes(output)


def decode_program(item, physical_size, decode=wire.decode):
    """Decode a compressed P2MR item with a fresh 4HALF decoder per stream."""
    size = decoded_size(item, physical_size)
    framed = item[:1] == FOUR_H_F16
    if framed != (size > WHOLE_LIMIT):
        raise ScriptFailure("wrong P2MR encoding for decoded size")
    try:
        if framed:
            return _decode_f16(memoryview(item), size, physical_size, decode)
        return decode(memoryview(item)[1:])
    except wire.Reject as error:
        raise ScriptFailure(f"invalid P2MR 4HALF stream: {error}") from error


def resolve_program(item, control, context, physical_size):
    """Return the authenticated decoded program; even a tagged item can be raw."""
    if not len(item) <= physical_size <= wire.MAX_OUTPUT:
        raise ScriptFailure("invalid physical witness size")
    if not valid_control_size(len(control)) or control[0] != (context.leaf_version | 1):
        raise ScriptFailure("invalid P2MR control block")
    if context.input_scriptpubkey == b"\x52\x20" + p2mr_root(context.tapleaf_hash(item), control):
        return item
    program = decode_program(item, physical_size)
    context.authenticate_leaf(program, control)
    return program


def encode_program(program, parser=None):
    """Build the deterministic relay candidate, including each inner selector."""
    if len(program) <= WHOLE_LIMIT:
        return FOUR_H + parse.encode(program, parser)
    if len(program) > wire.MAX_OUTPUT:
        raise ValueError("input exceeds the 4HALF output limit")
    if parser is None:
        with TemporaryDirectory(prefix="p2mr-f16-") as tmp:
            return encode_program(program, parse.build_parser(tmp))
    table = bytearray(FOUR_H_F16 + len(program).to_bytes(3, "little"))
    payloads = []
    for start in range(0, len(program), FRAME_BYTES):
        chunk = program[start:start + FRAME_BYTES]
        tagged = FOUR_H + parse.encode(chunk, parser)
        payload = tagged if len(tagged) < len(chunk) else chunk
        table.extend(len(payload).to_bytes(2, "little"))
        payloads.append(payload)
    return b"".join([table, *payloads])


def relay_programs(programs, physical_size_for_item, valid, parser=None):
    """Select presentations for authenticated programs in transaction input order.

    physical_size_for_item(index, item) counts the serialized witness of that
    input with the replacement. valid(items) rechecks the entire transaction
    with the selected items, including its weight, budgets and leaf predicates.
    """
    raw = tuple(programs)
    if parser is None:
        with TemporaryDirectory(prefix="p2mr-4h-") as tmp:
            return relay_programs(raw, physical_size_for_item, valid, parse.build_parser(tmp))
    candidates = []
    for index, program in enumerate(raw):
        encoded = encode_program(program, parser)
        if len(encoded) < len(program):
            size = physical_size_for_item(index, encoded)
            if len(encoded) <= size <= wire.MAX_OUTPUT and len(program) <= 16 * size:
                candidates.append(encoded)
                continue
        candidates.append(program)
    compact = tuple(candidates)
    if compact != raw and valid(compact):
        return compact
    if valid(raw):
        return raw
    raise ScriptFailure("no standard P2MR presentation")
