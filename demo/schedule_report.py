"""Scheduling backend for schedule.mjs. Read exact assembled bytes on stdin."""

from dataclasses import asdict
import json
import sys

from program_alternatives import alternatives
from program_schedule import analyze_zstd, explain_stock


def report(program, action, explain=False):
    stock = analyze_zstd(program)
    schedule = stock.schedule
    result = dict(answer=schedule.answer, reason=schedule.reason, scope=schedule.scope,
                  arrival=schedule.arrival, encoded=stock.encoded_size, choices=[])
    if explain and schedule.arrival is not None:
        result["pages"] = [asdict(use) for use in explain_stock(program, schedule.arrival)]
    if action != "check":
        for alt in alternatives(schedule):
            result["choices"].append(dict(method=alt.method, change=alt.change, size=len(alt.item)))
            if action == alt.method:
                result["output"] = (alt.item if action == "local" else alt.schedule.program).hex()
                break
    return result


if __name__ == "__main__":
    json.dump(report(sys.stdin.buffer.read(), sys.argv[1], "--explain" in sys.argv), sys.stdout)
