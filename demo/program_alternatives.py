"""Optional pre-funding search after analyzing one fixed RegScript layout.

Each candidate gets its own universal schedule check. The guarantee is
about page availability. Review policy semantics, signature messages,
transaction funding and relay separately before adopting a new leaf.
"""

from collections.abc import Iterator
from dataclasses import dataclass, field

import basic_zstd
from p2mr_transport import WHOLE_LIMIT, ZSTD
from page_schedule import PAGE_BYTES
from program_schedule import ScheduleResult, analyze_schedule, analyze_zstd
from register_deque import Routine, deque_program
from register_vm import scan_program
from script_vm import ScriptFailure


@dataclass(frozen=True)
class Alternative:
    method: str
    change: str
    schedule: ScheduleResult
    item: bytes = field(repr=False)


def _group_routines(program, directory, extensions):
    """Pack bodies in last static call order with unused bodies first."""
    spans = directory.routines
    if len(set(spans)) != len(spans):
        return None  # An alias must stay with its preceding definition.
    last = [-1] * len(spans)
    movable = True

    def record(pos, kind, *args):
        nonlocal movable
        if kind == "program" or (kind == "call" and pos <= directory.main_start):
            # Moving bytes could change a slice or a nested call's ordering.
            movable = False
        elif kind == "call":
            # With zero arity the ID ends every parsed call record.
            last[program[pos - 1]] = pos

    scan_program(program, event=record, extensions=extensions)
    order = sorted(range(len(spans)), key=last.__getitem__)
    if not movable or order == list(range(len(spans))):
        return None

    new_id = {old: new for new, old in enumerate(order)}
    main = bytearray(program[directory.main_start:])

    def retarget(pos, kind, *args):
        if kind == "call":
            main[pos - 1 - directory.main_start] = new_id[program[pos - 1]]

    scan_program(program, event=retarget, extensions=extensions)
    bodies = []
    for old in order:
        start, end = spans[old]
        returns = tuple(i for i in range(15) if directory.returns[old] >> i & 1)
        bodies.append(Routine(program[start:end], returns=returns))
    return deque_program(directory.regions, main, routines=bodies, contribution=directory.contribution)


def _split_pairs(program, older, extensions):
    """Remove late batch terminator reads without moving subsequent code."""
    trial = bytearray(program)
    previous = first = None
    left, right = len(program), 0

    def visit(pos, kind, *args):
        nonlocal previous, first, left, right
        if kind != "call":
            return
        # Only consecutive records of a zero-arity batch have consecutive
        # end positions. The completed scan guarantees a following ID or ff.
        if previous is None or previous + 1 != pos:
            first = pos
        elif first == previous and program[pos] == 0xff and (not older or pos // PAGE_BYTES in older):
            # 5d A B ff -> 5c A 5c B. No read of ff after returning from B.
            assert program[pos - 3] == 0x5d
            trial[pos - 3:pos + 1] = bytes([0x5c, program[pos - 2], 0x5c, program[pos - 1]])
            left, right = min(left, pos - 3), pos + 1
        previous = pos

    scan_program(program, event=visit, extensions=extensions)
    if not right:
        return None

    # Conservatively exclude the entire edited span, even gaps between
    # batches. An indexed slice can use any of the 256 loop ordinals.
    overlaps = False

    def check(pos, kind, *args):
        nonlocal overlaps
        if kind == "program":
            offset, length, indexed = args
            if offset < right and left < offset + length * (256 if indexed else 1):
                overlaps = True

    scan_program(program, event=check, extensions=extensions)
    return None if overlaps else bytes(trial)


def alternatives(result: ScheduleResult, *, extensions=False) -> Iterator[Alternative]:
    """Try same-leaf encodings and two size-preserving layout changes.

    Each suggestion is shorter than raw and has a universal tape. The
    original verdict is independent of which suggestions are available.
    """
    program = result.program
    if len(program) <= WHOLE_LIMIT:
        return
    try:
        directory, _, marker = scan_program(program, extensions=extensions)
    except ScriptFailure:
        return
    if marker:
        return

    if result.scope == "execution and matches" and result.answer != "yes":
        execution = analyze_schedule(program, extensions=extensions)
        if execution.answer == "yes":
            # A short copy can pin an entire page. Zstd's minMatch is a
            # search hint, so check the actual matches and tape again.
            tuned = analyze_zstd(program, min_match=6, extensions=extensions)
            if tuned.item is not None:
                yield Alternative("min6", "Set Zstd minMatch to 6", tuned.schedule, tuned.item)

            # Independent pages require no extra slots beyond execution.
            item = basic_zstd.encode_program(program)
            if item is not None:
                checked = execution.checked_item(item[len(ZSTD):])
                yield Alternative("local", "Use page-local matches", execution, checked)

    if not directory.routines or any(directory.arities):
        return
    for method, change, build in (
        ("split", "Split two-record batches", lambda: _split_pairs(program, set(result.older), extensions)),
        ("group", "Group independent routines by last call", lambda: _group_routines(program, directory, extensions)),
    ):
        trial = build()
        if trial is None or trial == program:
            continue
        assert len(trial) == len(program)
        _, _, success_marker = scan_program(trial, extensions=extensions)
        if success_marker:
            continue
        candidate = analyze_zstd(trial, extensions=extensions)
        if candidate.item is not None:
            yield Alternative(method, change, candidate.schedule, candidate.item)


def analyze_for_alternative(result: ScheduleResult, *, extensions=False) -> Alternative | None:
    """Prefer a same-leaf encoding. None means the bounded search found no candidate."""
    return next(alternatives(result, extensions=extensions), None)
