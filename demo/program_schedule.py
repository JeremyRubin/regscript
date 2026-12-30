"""Can one P2 tape cover every successful execution of a decoded program?

This is an authoring diagnostic. Validation checks the actual spend. Relay
checks size, expansion and the transaction budget separately.
"""

from bisect import bisect_right
from dataclasses import dataclass, field
from operator import itemgetter
from typing import Literal

import compact_zstd
from inline_repeat import MAX_BLOCK_WEIGHT, compact_size
from p2mr_transport import ZSTD
from page_schedule import PAGE_BYTES, SLOTS, PagePlan
from register_deque import BLOCK_COMPUTE_LIMIT
from register_validation import RegisterInput, verify_register_transaction
from register_vm import scan_program
from script_vm import ScriptFailure


@dataclass(frozen=True)
class ScheduleResult:
    # Keep the immutable input for optional follow-up analysis. No spend
    # contexts or witness examples are retained.
    program: bytes = field(repr=False)
    answer: Literal["yes", "no", "uncertain"]
    scope: Literal["execution only", "execution and matches"]
    reason: str
    tape: bytes | None = None
    # The arrival and 64 older pages that would occupy every slot.
    # These are a certificate only for "no", a possible conflict otherwise.
    arrival: int | None = None
    older: tuple[int, ...] = ()

    def checked_item(self, body: bytes) -> bytes:
        """Apply this tape to a compact body and check the complete decoded program."""
        if self.tape is None:
            raise ValueError("no shared tape")
        prefix = compact_size(len(self.program))
        body = prefix + self.tape + body[len(prefix) + len(self.tape):]
        if compact_zstd.decode(body, len(self.program)) != self.program:
            raise AssertionError("replacement tape changed the decoded program")
        return ZSTD + body


class _Limit(Exception):
    pass


def _pinned_uses(program, extensions):
    """A linear scan for programs too large to summarize precisely.

    Without PROGRAM reads, main advances even through IFs and batch
    continuations. Calls go to earlier bodies. Only a repeated body can
    rewind main, and its 255-byte limit permits one boundary crossing.
    """
    calls = set()
    uses = {}
    eligible = True

    def event(offset, kind, *args):
        nonlocal eligible
        if kind == "call":
            calls.add(args)
        elif kind == "repeat":
            end, count = args
            page = offset // PAGE_BYTES
            if count > 1 and page < (end - 1) // PAGE_BYTES:
                uses[page] = page + 1
        elif kind != "if":
            eligible = False

    _, _, marker = scan_program(program, event=event, extensions=extensions)
    if marker:
        return {}
    if not eligible:
        return None
    # Distinct routine ranges are disjoint. Expand each body only once,
    # even if a large batch calls the same routine or its aliases.
    for start, end in calls:
        for page in range(start // PAGE_BYTES, (end - 1) // PAGE_BYTES + 1):
            uses[page] = (len(program) - 1) // PAGE_BYTES
    return uses


@dataclass(frozen=True)
class PageRead:
    offset: int              # First byte read on this page.
    slice_at: int | None     # Last operand byte of the PROGRAM slice, if any.
    call_at: int | None = None  # Last operand byte of a call into this body.


class _Analysis:
    """Summarize a code range starting at frontier zero.

    Each entry p -> f means p may be read at frontier f. For an incoming
    frontier h the bound becomes max(h, f). Thus whole summaries can be
    reused across calls, even after a forward PROGRAM read.
    """

    def __init__(self, *, explain=False):
        self.reads = {} if explain else None
        self.events = []
        self.indexed = False
        self.cache = {}
        self.remaining = 500_000

    def event(self, offset, kind, *args):
        # Consecutive ordinary instructions need just one range.
        if len(self.events) >= 100_000:
            raise _Limit("scan exceeded 100,000 page-analysis events")
        self.events.append((offset, kind, args))
        if (kind == "program" and args[2]) or (kind == "if" and args[2] == 0x30):
            self.indexed = True

    def spend(self, n):
        self.remaining -= n
        if self.remaining < 0:
            raise _Limit("summary work exceeded 500,000 visits and page merges")

    def summarize(self, start, end, ordinal=None, depth=0):
        # Every live invocation has at most 255 calls, 32 IFs and 4 loops.
        # Even dead branches must stay within the analyzer's stack budget.
        if depth > 291:
            raise _Limit("syntactic call and control depth exceeds 291")
        self.spend(1)
        key = start, end, ordinal if self.indexed else None
        if key in self.cache:
            return self.cache[key]
        last = {}
        reads = {} if self.reads is not None else None

        def read(first, stop, frontier, slice_at=None):
            if stop <= first:
                return frontier
            lo, hi = first // PAGE_BYTES, (stop - 1) // PAGE_BYTES
            self.spend(hi - lo + 1)
            for page in range(lo, hi + 1):
                if reads is not None and (page not in last or last[page] < frontier):
                    reads[page] = PageRead(max(first, page * PAGE_BYTES), slice_at)
                last[page] = max(last.get(page, page), frontier)
            return max(frontier, hi)

        def visit(first, stop, frontier, iteration=ordinal, call_at=None):
            peak, uses, child = self.summarize(first, stop, iteration, depth + 1)
            self.spend(len(uses))
            for page, use in uses.items():
                if reads is not None and (page not in last or last[page] < max(frontier, use)):
                    # A cached callee can inherit a new high frontier from
                    # this caller. Keep a representative read for that use.
                    source = child[page]
                    if call_at is not None and source.call_at is None:
                        source = PageRead(source.offset, source.slice_at, call_at)
                    reads[page] = source
                last[page] = max(last.get(page, page), frontier, use)
            return max(frontier, peak)

        pos, frontier = start, 0
        while pos < end:
            self.spend(1)
            i = bisect_right(self.events, pos, key=itemgetter(0))
            if i == len(self.events) or self.events[i][0] > end:
                frontier = read(pos, end, frontier)
                break
            at, kind, args = self.events[i]
            frontier = read(pos, at, frontier)
            pos = at
            if kind == "call":
                # The preceding read includes all arguments. Read the next ID
                # only after the preceding callee has returned.
                frontier = visit(*args, frontier, call_at=at - 1)
            elif kind == "program":
                offset, size, indexed = args
                if indexed:
                    offset += (ordinal or 0) * size
                if offset + size <= self.size:
                    frontier = read(offset, offset + size, frontier, slice_at=at - 1)
            elif kind == "repeat":
                pos, count = args
                # Without ordinal-dependent reads, the second visit already
                # enters at the highest frontier any later visit could see.
                for j in range(count if self.indexed else min(count, 2)):
                    frontier = visit(at, pos, frontier, j)
            elif kind == "if":
                middle, pos, selector = args
                # Literal selectors give 0..15, then all-zero strings.
                if 0x10 <= selector < 0x30:
                    condition = 0x10 < selector < 0x20
                elif selector == 0x30 and ordinal is not None:
                    condition = bool(ordinal)
                else:
                    condition = None
                # Both arms start at the same frontier. Only their suffix
                # can observe the maximum of the two outgoing frontiers.
                yes = visit(at, middle, frontier) if condition is not False else frontier
                no = visit(middle, pos, frontier) if condition is not True else frontier
                frontier = max(yes, no)
            else:
                raise _Limit(f"unsupported scan event {kind}")
        self.cache[key] = frontier, last, reads
        return self.cache[key]

    def uses(self, program, *, extensions=False):
        self.size = len(program)
        try:
            directory, _, marker = scan_program(program, event=self.event, extensions=extensions)
            if marker:
                return {}
            _, last, self.reads = self.summarize(directory.main_start, self.size)
            return last
        except _Limit:
            uses = _pinned_uses(program, extensions)
            if uses is None:
                raise
            return uses


def _conflict(program, plan, answer, scope, reason):
    """Report the first arrival for which PagePlan.encode ran out of slots."""
    freed = [0] * (len(plan.expiry) + 1)
    live = 0
    for page, end in enumerate(plan.expiry):
        live -= freed[page]
        if live == SLOTS:
            older = tuple(i for i in range(page) if plan.expiry[i] >= page)
            return ScheduleResult(program, answer, scope, reason, arrival=page, older=older)
        live += 1
        freed[end + 1] += 1
    raise AssertionError("planner failed without a live-page conflict")


def _check_inputs(program, examples):
    if not isinstance(program, bytes) or not 0 < len(program) <= MAX_BLOCK_WEIGHT:
        raise ValueError("expected a nonempty decoded program up to 4,000,000 bytes")
    # A conflict needs at most one spend per older page at the arrival.
    if len(examples) > SLOTS:
        raise ValueError(f"supply at most {SLOTS} single-input examples")


def analyze_schedule(program: bytes, *, match_expiry=None, extensions=False,
                     examples: tuple[RegisterInput, ...] = ()) -> ScheduleResult:
    """Return a universal tape, a witnessed obstruction, or an inconclusive result.

    match_expiry, if supplied, must be the exact inclusive last-use array
    from z16_plan for the chosen encoding of program. Without it the result
    concerns execution alone (sufficient for independent-page matches).
    Examples are optional single-input raw spends. Only successful replays
    can rule out a common tape. Different spends may still fit individually.
    """
    _check_inputs(program, examples)
    scope = "execution only" if match_expiry is None else "execution and matches"
    lower = PagePlan(len(program))
    count = len(lower.expiry)
    if match_expiry is not None:
        if len(match_expiry) != count or any(type(end) is not int or not p <= end < count
                                             for p, end in enumerate(match_expiry)):
            raise ValueError("invalid match expiry array")
        lower.expiry[:] = match_expiry
    if count <= SLOTS:
        return ScheduleResult(program, "yes", scope, "resident program", b"")
    if lower.encode() is None:
        return _conflict(program, lower, "no", scope, "match sources alone fill all slots")

    upper = PagePlan(len(program))
    upper.expiry[:] = lower.expiry
    try:
        uses = _Analysis().uses(program, extensions=extensions)
    except ScriptFailure as error:
        return ScheduleResult(program, "uncertain", scope, f"structural scan failed: {error}")
    except _Limit as error:
        uncertain = ScheduleResult(program, "uncertain", scope, str(error))
    else:
        for page, end in uses.items():
            upper.expiry[page] = max(upper.expiry[page], end)
        tape = upper.encode()
        if tape is not None:
            return ScheduleResult(program, "yes", scope, "covers all execution paths", tape)
        uncertain = _conflict(program, upper, "uncertain", scope,
                              "possible reads fill all slots; path feasibility is unproven")

    # A static overestimate cannot prove failure. Replay bounded examples
    # against the original raw program to obtain a lower bound instead.
    successful = []
    for index, entry in enumerate(examples):
        if not isinstance(entry, RegisterInput) or len(entry.witness) < 3 or entry.witness[1] != program:
            raise ValueError("expected a raw example for this program")
        plans = {}
        try:
            entry.context.authenticate_leaf(program, entry.witness[2])
            verify_register_transaction((entry,), BLOCK_COMPUTE_LIMIT, plans=plans, extensions=extensions)
        except ScriptFailure:
            continue
        successful.append(index)
        lower.expiry = [max(a, b) for a, b in zip(lower.expiry, plans[0].expiry, strict=True)]
        if lower.encode() is None:
            return _conflict(program, lower, "no", scope,
                             f"successful example indices {successful} fill all slots")
    return uncertain


@dataclass(frozen=True)
class ZstdResult:
    schedule: ScheduleResult
    encoded_size: int | None
    item: bytes | None


def analyze_zstd(program: bytes, *, examples: tuple[RegisterInput, ...] = (), min_match: int = 0,
                 extensions=False) -> ZstdResult:
    """Try one stock encoding. Offer an item only if shorter and universally scheduled.

    The encoded size includes the selector, prefix, tape and blocks. If no
    compact candidate exists, report execution-only feasibility instead.
    Witness expansion, funding and authentication still need a transaction.
    """
    _check_inputs(program, examples)
    # With no VM reads the planner records exactly the match requirements
    # of these blocks. Retaping preserves their bytes and the item size.
    matches = PagePlan(len(program))
    body = compact_zstd.encode(program, matches, min_match=min_match)
    if body is None:
        return ZstdResult(analyze_schedule(program, examples=examples, extensions=extensions), None, None)
    result = analyze_schedule(program, match_expiry=matches.expiry, examples=examples, extensions=extensions)
    size = len(ZSTD) + len(body)
    if result.tape is None or size >= len(program):
        return ZstdResult(result, size, None)
    return ZstdResult(result, size, result.checked_item(body))


@dataclass(frozen=True)
class PageUse:
    page: int
    execution_until: int | None
    read: PageRead | None
    match_until: int | None


def explain_stock(program: bytes, arrival: int, *, extensions=False) -> list[PageUse]:
    """Explain the static upper bound at one arrival, including stock matches.

    Each execution location is one possible reason to keep the page.
    Different locations may require different branches. The linear scan
    fallback supplies conservative lifetimes without locations.
    """
    _check_inputs(program, ())
    matches = PagePlan(len(program))
    if not 0 <= arrival < len(matches.expiry):
        raise ValueError("arrival outside the decoded program")
    if compact_zstd.encode(program, matches) is None:
        matches = PagePlan(len(program))
    analysis = _Analysis(explain=True)
    uses = analysis.uses(program, extensions=extensions)
    report = []
    for page in range(arrival):
        execution = uses.get(page, page)
        match = matches.expiry[page]
        if max(execution, match) >= arrival:
            report.append(PageUse(page, execution if execution >= arrival else None,
                                  analysis.reads.get(page) if execution >= arrival else None,
                                  match if match >= arrival else None))
    return report
