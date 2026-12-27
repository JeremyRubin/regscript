"""Produce Zstd-P2 teaching examples from the reference planner and real spends."""

from pathlib import Path

from sample_common import DEQUE_LEAF_VERSION, assemble_program

import compact_zstd
from fips205_spend import make_p2mr_transaction
from page_schedule import PagePlan
from program_alternatives import analyze_for_alternative
from program_schedule import _Analysis, analyze_schedule
from register_deque import BLOCK_COMPUTE_LIMIT
from register_validation import RegisterInput, verify_register_transaction


EXAMPLES = (
    ("p2-forward", "1 · Sweep forward", "yes",
     "Hash 256 consecutive slices. Follow the loop on page 0 as the read position advances.",
     "The loop returns to page 0 after every slice. Once Zstd finishes copying from an earlier data page, the buffer can reuse its slot."),
    ("p2-uncertain", "2 · A branch that cannot run", "uncertain",
     "The witness passes VERIFY. Find the branch that still affects the all-path schedule.",
     "Only zero passes VERIFY, so execution skips the call. The checker considers both branches and reserves space for a call that would need every earlier page."),
    ("p2-split", "3 · Free one slot", "no",
     "Select page 63 in Scheduling, then preview the effect of splitting the batch into two calls.",
     "The second call loads page 64 and revisits pages 0–62. The caller still needs one byte on page 63 to see where the batch ends. That single byte keeps the whole page in memory."),
    ("p2-matches", "4 · A match in unused code", "no",
     "The program never calls the second routine. See how Zstd still depends on its bytes.",
     "Execution needs pages 0–62. The routine on page 63 never runs, but Zstd copies a phrase from it to build page 64. That fills all 64 slots before the new page arrives."),
)


def _spend(program, stream, item):
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    entry = RegisterInput(tx.context, (stream, item, tx.control_block))
    plans = {}
    verify_register_transaction((entry,), BLOCK_COMPUTE_LIMIT, plans=plans)
    return entry, plans[0].expiry


def schedule_samples():
    for name, label, expected, description, explain in EXAMPLES:
        source = Path(__file__).with_name(name + ".reg").read_text()
        stream = bytes(4) if name == "p2-uncertain" else b""
        program = assemble_program(source)
        entry, witnessed = _spend(program, stream, program)
        matches = PagePlan(len(program))
        body = compact_zstd.encode(program, matches)
        assert body is not None and len(body) + 1 < len(program)
        result = analyze_schedule(program, match_expiry=matches.expiry, examples=(entry,))
        assert result.answer == expected, (name, result.reason)
        uses = _Analysis().uses(program)
        execution = [uses.get(i, i) for i in range(len(matches.expiry))]
        scheduling = dict(bodyHex=body.hex(), answer=result.answer, explain=explain,
                          execution=execution, matches=matches.expiry)

        if result.answer == "yes":
            _spend(program, stream, result.checked_item(body))
        elif result.answer == "no":
            # Keep a replayed lower bound separate from possible execution reads.
            scheduling["witnessed"] = witnessed
            alt = analyze_for_alternative(result)
            assert alt is not None and alt.method == ("split" if name == "p2-split" else "local")
            _spend(alt.schedule.program, stream, alt.item)
            if alt.method == "split":
                scheduling["splitBodyHex"] = compact_zstd.encode(alt.schedule.program).hex()

        yield name, label, description, dict(assembly=source, streamHex=stream.hex(),
                                              leafVersion=DEQUE_LEAF_VERSION, scheduling=scheduling)
