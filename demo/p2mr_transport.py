"""Raw-first P2MR authentication and compact Zstd relay policy."""

import compact_zstd
from compact_zstd import LIMIT, WHOLE_LIMIT
from inline_repeat import compact_size
from page_schedule import PageSchedule, schedule_size
from register_vm import DEQUE_LEAF_VERSION
from script_vm import ScriptFailure, p2mr_root, valid_control_size


TAPSCRIPT = 0xC0
ZSTD = b"\x04"


def decoded_size(item, physical_size):
    """Check the header and expansion limit before allocating output."""
    if not len(item) <= physical_size <= LIMIT:
        raise ScriptFailure("invalid physical witness size")
    if item[:1] != ZSTD:
        raise ScriptFailure("unknown P2MR program encoding")
    size = compact_zstd.decoded_size(item[1:])
    if not size:
        raise ScriptFailure("invalid compact Zstd prefix")
    if size > 16 * physical_size:
        raise ScriptFailure("P2MR program expansion limit")
    return size


def decode_program(item, physical_size):
    """Decode the entire item, checking all scheduled match sources."""
    size = decoded_size(item, physical_size)
    output = compact_zstd.decode(item[1:], size)
    if output is None:
        raise ScriptFailure("invalid compact Zstd stream")
    return output


def resolve_leaf(item, control, context, physical_size):
    """Return the authenticated program and its leaf hash, trying raw bytes first."""
    if not len(item) <= physical_size <= LIMIT:
        raise ScriptFailure("invalid physical witness size")
    if not valid_control_size(len(control)) or control[0] != (context.leaf_version | 1):
        raise ScriptFailure("invalid P2MR control block")
    leaf = context.tapleaf_hash(item)
    if context.input_scriptpubkey == b"\x52\x20" + p2mr_root(leaf, control):
        return item, leaf
    if context.leaf_version == TAPSCRIPT:
        raise ScriptFailure("Tapscript requires a raw P2MR commitment")
    program = decode_program(item, physical_size)
    return program, context.authenticate_leaf(program, control)


def resolve_program(item, control, context, physical_size):
    return resolve_leaf(item, control, context, physical_size)[0]


def execution_schedule(item, program):
    """Recover the schedule only after raw-first authentication."""
    size = len(program)
    if item == program or size <= WHOLE_LIMIT:
        return None
    start = 1 + len(compact_size(size))
    return PageSchedule(size, item[start:start + schedule_size(size)])


def encode_program(program, *, plan=None):
    """Add canonical match uses to the spend's page plan. None means no fit."""
    body = compact_zstd.encode(program, plan)
    return None if body is None else ZSTD + body


def relay_programs(leaves, physical_size_for_item, valid, *, plans=None):
    """Select presentations for authenticated programs in transaction input order.

    Each leaf is an authenticated (version, program) pair. Unassigned
    versions have no local relay rules. Tapscript stays raw.
    Supply execution plans by input index for large RegScript programs.
    physical_size_for_item(index, item) counts the serialized witness of that
    input with the replacement. valid(items) rechecks the entire transaction
    with the selected items, including its weight, budgets and leaf predicates.
    """
    leaves = tuple(leaves)
    if any(version not in (TAPSCRIPT, DEQUE_LEAF_VERSION) for version, _ in leaves):
        raise ScriptFailure("unknown P2MR leaf version for relay")
    raw = tuple(program for _, program in leaves)
    candidates = []
    for index, (version, program) in enumerate(leaves):
        if version == TAPSCRIPT:
            candidates.append(program)
            continue
        plan = plans.get(index) if plans is not None else None
        encoded = encode_program(program, plan=plan)
        if encoded is not None and len(encoded) < len(program):
            size = physical_size_for_item(index, encoded)
            if len(encoded) <= size <= LIMIT and len(program) <= 16 * size:
                candidates.append(encoded)
                continue
        candidates.append(program)
    compact = tuple(candidates)
    if compact != raw and valid(compact):
        return compact
    if valid(raw):
        return raw
    raise ScriptFailure("no standard P2MR presentation")
