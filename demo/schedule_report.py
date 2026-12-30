"""Scheduling backend for schedule.mjs. Read exact assembled bytes on stdin."""

from dataclasses import asdict
import json
import sys

from page_schedule import PAGE_BYTES
from program_alternatives import alternatives
from program_schedule import analyze_zstd, explain_stock
from register_vm import scan_program


def boundary_hints(program, pages):
    """Suggest moving a small routine only if it accounts for both reads."""
    live = {p.page: p for p in pages}
    directory, _, _ = scan_program(program, extensions=True)
    for start, stop in dict.fromkeys(directory.routines):
        left = start // PAGE_BYTES
        boundary = (left + 1) * PAGE_BYTES
        if stop <= boundary or stop - start > PAGE_BYTES:
            continue
        a, b = live.get(left), live.get(left + 1)
        if not all(p and p.read and p.read.call_at is not None and p.read.slice_at is None
                   and start <= p.read.offset < stop for p in (a, b)):
            continue
        # Move away from a page only if matches do not also keep it live.
        shifts = []
        if a.match_until is None:
            shifts.append(boundary - start)
        if b.match_until is None:
            shifts.append(boundary - stop)
        if shifts:
            yield dict(start=start, length=stop - start, page=left, shifts=sorted(shifts, key=abs))


def report(program, action, explain=False):
    # schedule.mjs assembles the extended grammar. A base scan would
    # accept at its first extension and miss every execution read.
    stock = analyze_zstd(program, extensions=True)
    schedule = stock.schedule
    result = dict(answer=schedule.answer, reason=schedule.reason, scope=schedule.scope,
                  arrival=schedule.arrival, encoded=stock.encoded_size, choices=[])
    if explain and schedule.arrival is not None:
        pages = explain_stock(program, schedule.arrival, extensions=True)
        result["pages"] = [asdict(use) for use in pages]
        if action == "suggest":
            result["hints"] = list(boundary_hints(program, pages))
    if action != "check":
        for alt in alternatives(schedule, extensions=True):
            result["choices"].append(dict(method=alt.method, change=alt.change, size=len(alt.item)))
            if action == alt.method:
                result["output"] = (alt.item if alt.schedule.program == program else alt.schedule.program).hex()
                break
    return result


if __name__ == "__main__":
    json.dump(report(sys.stdin.buffer.read(), sys.argv[1], "--explain" in sys.argv), sys.stdout)
