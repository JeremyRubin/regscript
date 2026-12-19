"""Run the funded P2 cases after lake build regscript_base (Python 3.14)."""

import json
from pathlib import Path
import subprocess

from check_spends import base_request, receipt, signed_sample
from compact_zstd import decode
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from p2mr_transport import WHOLE_LIMIT, ZSTD, decode_program, encode_program
from register_deque import call_routine, deque_program
from register_vm import DEQUE_LEAF_VERSION, policy_arg, policy_const, policy_if


ANNEX = b"\x50" + bytes(8192)  # Fund the 16x expansion limit.
REJECT = dict(ok=False, balance=0, spent=0, remaining=0, dispatches=0, hashCalls=0, hashBlocks=0)


def funded(program, stream):
    """Use the reference VM's exact budget for both presentations of one leaf."""
    tx = make_p2mr_transaction(program, ANNEX, leaf_version=DEQUE_LEAF_VERSION)
    case = receipt("scheduled", signed_sample({}, program, stream, tx, None))
    request = base_request(case)
    request["ticks"] = case["spent"]
    expected = {key: case[key] for key in ("spent", "dispatches", "hashCalls", "hashBlocks")}
    return request, expected | dict(ok=True, balance=0, remaining=0)


def present(request, item):
    stream, _, control, annex = request["witness"]
    return request | {"witness": [stream, item.hex(), control, annex]}


def choose(item, program, slot):
    assert WHOLE_LIMIT < len(program) <= WHOLE_LIMIT + 2048
    prefix = ZSTD + compact_size(len(program))
    assert item.startswith(prefix)
    return prefix + bytes([slot]) + item[len(prefix) + 1:]


def cases():
    # Four banks also make raw authentication start with the Zstd tag.
    # Routine 0 is on page 0. The unused routine places main on page 64.
    padding = policy_const(1, bytes(507)) * 255 + policy_const(1, bytes(490))
    main = policy_arg(0) + policy_if(0, call_routine(0))
    program = deque_program([(1, 1)] * 4, main, routines=[policy_const(0, b""), padding])
    assert program.startswith(ZSTD) and len(program) == WHOLE_LIMIT + len(main)
    item = encode_program(program)
    keep = choose(item, program, 1)
    evict = choose(item, program, 0)
    # Both schedules pass every match check and deliver identical bytes.
    for encoded in (keep, evict):
        assert decode_program(encoded, len(encoded) + len(ANNEX)) == program

    call, ok = funded(program, b"\x01\x01")
    skip, skipped = funded(program, b"\x00")
    yield "raw call", call, ok
    yield "scheduled call", present(call, keep), ok
    yield "expired callee", present(call, evict), REJECT
    yield "untaken call", present(skip, evict), skipped
    yield "short budget", present(call, keep) | {"ticks": call["ticks"] - 1}, REJECT
    without_annex = present(call, keep)["witness"][:-1]
    yield "expansion bound", call | {"witness": without_annex}, REJECT

    # Change a literal in the unused routine, keeping the original funding.
    # Even a well-formed replacement with a skipped call must authenticate.
    changed = program[:32] + bytes([program[32] ^ 1]) + program[33:]
    other = encode_program(changed)
    assert decode_program(other, len(other) + len(ANNEX)) == changed
    yield "uncommitted literal", present(skip, other), REJECT

    # Structural SUCCESS omits execution reads, never match validation.
    early = deque_program([], b"\xf0" + b"AB" * 65540)
    request, accepted = funded(early, b"")
    encoded = encode_program(early)
    assert accepted["dispatches"] == 0
    yield "structural success", present(request, encoded), accepted
    stale = choose(encoded, early, 63)
    assert decode(stale[1:], len(early)) is None
    yield "expired match after success", present(request, stale), REJECT


def main():
    checks = list(cases())
    runner = Path(__file__).resolve().parent / ".lake/build/bin/regscript_base"
    result = subprocess.run([runner], check=True, text=True, stdout=subprocess.PIPE,
                            input="".join(json.dumps(req) + "\n" for _, req, _ in checks))
    for (name, _, expected), line in zip(checks, result.stdout.splitlines(), strict=True):
        actual = json.loads(line)
        if actual != expected:
            raise ValueError(f"{name} returned {actual}, expected {expected}")
    print(f"Matched {len(checks)} raw and scheduled verification receipts.")


if __name__ == "__main__":
    main()
