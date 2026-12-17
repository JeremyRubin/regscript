"""Raw-first P2MR authentication with 4HALF and 4HALF-P2."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from page_schedule import PagePlan, PageSchedule, schedule_size
from script_vm import ScriptFailure, p2mr_root, valid_control_size

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from studies.stark.ladder import parse, wire


FOUR_H = b"\x04"
FOUR_H_P2 = b"\x05"
WHOLE_LIMIT = 128 * 1024


def decoded_size(item, physical_size):
    """Check the header before allocation. P2MR selects the codec separately."""
    if not len(item) <= physical_size <= wire.MAX_OUTPUT:
        raise ScriptFailure("invalid physical witness size")
    if len(item) < 4 or item[:1] not in (FOUR_H, FOUR_H_P2):
        raise ScriptFailure("unknown or truncated P2MR program encoding")
    size = int.from_bytes(item[1:4], "little")
    if item[:1] == FOUR_H:
        size &= 0x3fffff
    if size > min(wire.MAX_OUTPUT, 16 * physical_size):
        raise ScriptFailure("P2MR program expansion limit")
    return size


def _decode_p2(item, size, physical_size, decode):
    start = 4 + schedule_size(size)
    inner = item[start:]
    if inner[:1] != FOUR_H or decoded_size(inner, physical_size) != size:
        raise ScriptFailure("invalid 4HALF-P2 inner header")
    schedule = PageSchedule(size, item[4:start])
    output = wire.decode(inner[1:], check_match=schedule.check_match)
    # An optional independent decoder checks the same stream. It cannot
    # substitute for checking the lifetime of each match source.
    if decode is not wire.decode and decode(inner[1:]) != output:
        raise ScriptFailure("4HALF decoder disagreement")
    return output


def decode_program(item, physical_size, decode=wire.decode):
    """Decode the entire item, including match checks for scheduled pages."""
    size = decoded_size(item, physical_size)
    if (item[:1] == FOUR_H) != (size <= WHOLE_LIMIT):
        raise ScriptFailure("wrong P2MR encoding for decoded size")
    try:
        if item[:1] == FOUR_H_P2:
            return _decode_p2(memoryview(item), size, physical_size, decode)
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


def execution_schedule(item, program):
    """Recover the schedule only after raw-first authentication."""
    if item != program and item[:1] == FOUR_H_P2:
        return PageSchedule(len(program), item[4:4 + schedule_size(len(program))])
    return None


def encode_program(program, parser=None, *, plan=None):
    """Add canonical match uses to the spend's page plan. None means no fit."""
    stream = parse.encode(program, parser)
    if len(program) <= WHOLE_LIMIT:
        return FOUR_H + stream
    if plan is None:
        plan = PagePlan(len(program))
    elif plan.size != len(program):
        raise ValueError("wrong program length for page plan")
    if wire.decode(stream, check_match=plan.check_match) != program:
        raise ValueError("4HALF encoder changed the program")
    tape = plan.encode()
    if tape is None:
        return None
    return FOUR_H_P2 + len(program).to_bytes(3, "little") + tape + FOUR_H + stream


def relay_programs(programs, physical_size_for_item, valid, parser=None, *, plans=None):
    """Select presentations for authenticated programs in transaction input order.

    Supply execution plans by input index for large RegScript programs.
    physical_size_for_item(index, item) counts the serialized witness of that
    input with the replacement. valid(items) rechecks the entire transaction
    with the selected items, including its weight, budgets and leaf predicates.
    """
    raw = tuple(programs)
    if parser is None:
        with TemporaryDirectory(prefix="p2mr-4h-") as tmp:
            return relay_programs(raw, physical_size_for_item, valid, parse.build_parser(tmp), plans=plans)
    candidates = []
    for index, program in enumerate(raw):
        plan = plans.get(index) if plans is not None else None
        encoded = encode_program(program, parser, plan=plan)
        if encoded is not None and len(encoded) < len(program):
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
