"""Replay authenticated bank, word, signature-site and curve spends in each VM.

Build regscript_bench with Lake and make bench in interpreter first. Pass
--nano-raw to include the closed scalar program on original spend inputs.
"""

import argparse
import os
import subprocess

from bench_vm import LEAN, ROOT, encode
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from register_deque import BankOp, bank_op, batch, call_routine, deque_program
from register_fips205 import LITERAL, emit
from register_policy import PolicyOp, WordFormat, word
from register_vm import DEQUE_LEAF_VERSION, SIGSITE_SAVE, Op, policy_arg, policy_if, policy_op
from sample_common import signed_sample


def cases():
    value = 1 << 32
    fmt = WordFormat.UNSIGNED_LE
    expected = compact_size(value)
    codec = (emit(Op.READ, 0, 8)
             + policy_op(PolicyOp.PACK, 1, 0, fmt)
             + policy_op(PolicyOp.UNPACK, 2, 1, fmt)
             + policy_op(PolicyOp.PACKCOMPACT, 3, 2)
             + emit(Op.VERIFY_EQUAL, 3, LITERAL, len(expected), *expected))
    yield "compact-size-64", deque_program([], codec), word(value), word(value + 1)

    # An empty argument selects the SAVE arm. A true argument reaches
    # the empty REPEAT, which fails only when executed.
    skipped = emit(Op.REPEAT, 0, 255, 0)
    save = policy_op(PolicyOp.SIGSITE, 0, SIGSITE_SAVE, 0)
    site = policy_arg(0) + policy_if(0, skipped, save)
    yield "site-after-empty-repeat", deque_program([], site), b"\x00", b"\x01\x01"

    # On this one-byte explicit domain, the witness (r=0,s=1) verifies
    # and (r=0,s=2) fails for x=0 and a 32-byte zero message.
    schnorr = (policy_op(PolicyOp.LOADCURVE, 0, 1, 15, 0, 1, 0, 1, 7)
               + emit(Op.READ, 0, 1) + emit(Op.READ, 1, 2) + emit(Op.READ, 2, 32)
               + policy_op(PolicyOp.BIP340SCHNORR, 3, 0, 1, 2)
               + policy_op(PolicyOp.VERIFY, 0, 3))
    yield "explicit-curve", deque_program([], schnorr), bytes((0, 0, 1)) + bytes(32), bytes((0, 0, 2)) + bytes(32)

    # Two calls fill bank 0. Each BATCH visit starts its cursor at the
    # newest slot, moves one slot older, and passes both bytes to routine 1.
    push = emit(Op.READ, 0, 1) + bank_op(BankOp.PUSH, 0, 0)
    checks = emit(Op.VERIFY_EQUAL, 0, LITERAL, 1, ord("a")) + emit(Op.VERIFY_EQUAL, 1, LITERAL, 1, ord("b"))
    schedule = batch(2, [0, 2], [0], [(1, [(0, 1), (0, -1)])])
    main = call_routine(0) * 2 + schedule
    yield "call-batch-bank", deque_program([(1, 2)], main, routines=[push, checks]), b"ab", b"ac"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nano-raw", action="store_true", help="also replay the complete scalar lowering")
    args = parser.parse_args()
    lean = LEAN / ".lake/build/bin/regscript_bench"
    regular = ROOT / "interpreter" / os.environ.get("BUILD", "build") / "regscript_bench"
    modes = {"Regular": [regular], "Base": [lean], "Integrated Nano": [lean, "--nano"]}
    if args.nano_raw:
        modes["Scalar Nano"] = [lean, "--nano-raw"]

    for name, program, good, changed in cases():
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        case = signed_sample({}, program, good, tx, None)
        ctx, expected = case["context"], case["expected"]
        transaction = [ctx["outpointHex"], int(ctx["inputAmount"]).to_bytes(8, "little").hex(),
                       ctx["spentScriptHex"], ctx["outputHex"], str(expected["spent"] + expected["remaining"])]
        suffix = ("\n".join(transaction) + "\n").encode("ascii")
        for label, (binary, *flags) in modes.items():
            for stream, reject in ((good, False), (changed, True)):
                data = encode({**case, "streamHex": stream.hex()}, reject=reject) + suffix
                subprocess.run([binary, "1", "--transaction", *flags], input=data, check=True,
                               stdout=subprocess.DEVNULL)
            print(f"{label}: {name} accepted with {expected['remaining']} remaining, "
                  "changed witness rejected", flush=True)


if __name__ == "__main__":
    main()
