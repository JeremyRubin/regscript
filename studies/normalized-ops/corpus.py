"""Replay the published signatures and report their normalized operation counts."""

import argparse
from ctypes import CDLL
import json
from pathlib import Path

from bench import BLOCK_OVERHEAD_WU, LIMIT, normalized_cost
from count import observed
from fixture import ROOT, application_fixture, finney_fixture, fips_fixture, stwo_fixture
from fips205_spend import make_p2mr_transaction
from register_deque import BankOp, bank_op, deque_program
from register_fips205 import emit, static_repeat
from register_vm import DEQUE_LEAF_VERSION, Op, PolicyOp, policy_op


def check_runtime_age(lib):
    # TAKE reads a witness-supplied age. The static bound uses bank capacity,
    # while the executed count includes only the slots above the selected one.
    push = emit(Op.READ, 0, 1) + bank_op(BankOp.PUSH, 0, 0)
    main = (static_repeat(3, push) + policy_op(PolicyOp.LOAD32, 1)
            + policy_op(PolicyOp.TAKE, 2, 1) + emit(Op.READ, 3, 1) + emit(Op.VERIFY_EQUAL, 2, 3))
    code = deque_program([(1, 5)], main)
    tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
    assert normalized_cost(lib, code) == 11 + 4
    for age, expected in enumerate((b"c", b"b", b"a")):
        stream = b"abc" + age.to_bytes(4, "little") + expected
        counts = observed(code, stream, tx.context, tx.control_block)
        assert counts["shifted_slots"] == age and counts["total"] == 11 + age


def summarize(lib, fixture):
    tx = fixture.tx
    counts = observed(fixture.program, fixture.stream, tx.context, tx.control_block, tx.context.annex)
    assert counts["dispatches"] == fixture.dispatches
    reserved = normalized_cost(lib, fixture.program)
    if not 0 < counts["total"] <= reserved <= LIMIT:
        raise ValueError(f"{fixture.name}: observed {counts['total']}, reserved {reserved}")
    weight = fixture.weight()
    by_ops = LIMIT // reserved
    by_weight = (LIMIT - BLOCK_OVERHEAD_WU) // weight
    return dict(observed=counts, reserved=reserved, transaction_weight=weight,
                reserved_percent=round(100 * reserved / LIMIT, 5),
                spends_by_ops=by_ops, spends_by_weight=by_weight,
                spends_by_both=min(by_ops, by_weight))


def signed_fixtures(stwo_batch, stwo_plain_call, stwo_diagnostic, finney_file):
    yield fips_fixture()
    for path in sorted((ROOT / "demo/vectors/deque").glob("*.json")):
        yield application_fixture(path)
    for variant, folder in (("batch", stwo_batch), ("plain_call", stwo_plain_call),
                            ("batch_diagnostic", stwo_diagnostic)):
        if folder:
            yield stwo_fixture(folder, variant)
    if finney_file:
        yield finney_fixture(finney_file)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="candidate.so produced by build.py")
    parser.add_argument("--stwo-batch", type=Path)
    parser.add_argument("--stwo-plain-call", type=Path)
    parser.add_argument("--stwo-diagnostic", type=Path)
    parser.add_argument("--finney-file", type=Path, help="cached Finney fixture from the native benchmark")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    lib = CDLL(str(args.library.resolve()))
    check_runtime_age(lib)
    cases = signed_fixtures(args.stwo_batch, args.stwo_plain_call, args.stwo_diagnostic, args.finney_file)
    report = {f.name: summarize(lib, f) for f in cases}
    assert report["shrincs-stateful"]["observed"]["shifted_slots"] == 5
    print(json.dumps(dict(normalized_cap=LIMIT, reserved_block_overhead_wu=BLOCK_OVERHEAD_WU,
                          fixtures=report), indent=2))


if __name__ == "__main__":
    main()
