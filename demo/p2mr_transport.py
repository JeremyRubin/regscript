"""Raw-first P2MR authentication and ForHALF Compression (Julian Moik's 4H)."""

from pathlib import Path
import sys

from script_vm import ScriptFailure, p2mr_root, valid_control_size

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from studies.stark.ladder import parse, wire


FOUR_H = b"\x04"


def decoded_size(item, physical_size):
    """Check the tagged item and its input's expansion limit before allocation."""
    if not len(item) <= physical_size <= wire.MAX_OUTPUT:
        raise ScriptFailure("invalid physical witness size")
    if len(item) < 4 or item[:1] != FOUR_H:
        raise ScriptFailure("unknown or truncated P2MR program encoding")
    size = int.from_bytes(item[1:4], "little") & 0x3fffff
    if size > min(wire.MAX_OUTPUT, 16 * physical_size):
        raise ScriptFailure("P2MR program expansion limit")
    return size


def resolve_program(item, control, context, physical_size):
    """Return the authenticated decoded program; even a tagged item can be raw."""
    if not len(item) <= physical_size <= wire.MAX_OUTPUT:
        raise ScriptFailure("invalid physical witness size")
    if not valid_control_size(len(control)) or control[0] != (context.leaf_version | 1):
        raise ScriptFailure("invalid P2MR control block")
    if context.input_scriptpubkey == b"\x52\x20" + p2mr_root(context.tapleaf_hash(item), control):
        return item
    decoded_size(item, physical_size)
    try:
        program = wire.decode(memoryview(item)[1:])
    except wire.Reject as error:
        raise ScriptFailure(f"invalid P2MR ForHALF stream: {error}") from error
    context.authenticate_leaf(program, control)
    return program


def encode_program(program, parser=None):
    """Build the deterministic relay candidate; the optional parser can be reused."""
    return FOUR_H + parse.encode(program, parser)


def relay_programs(programs, physical_size_for_item, valid, parser=None):
    """Select presentations for authenticated programs in transaction input order.

    physical_size_for_item(index, item) counts the serialized witness of that
    input with the replacement. valid(items) rechecks the entire transaction
    with the selected items, including its weight, budgets and leaf predicates.
    """
    raw = tuple(programs)
    if parser is None:
        from tempfile import TemporaryDirectory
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
