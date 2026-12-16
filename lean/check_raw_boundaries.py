"""Replay authenticated bank, hash, word, signature-site and curve spends in each VM.

Build regscript_bench with Lake and make bench in interpreter first. Pass
--nano-raw to include the closed scalar program on original spend inputs.
"""

import argparse
import hashlib
import os
import subprocess

from bench_vm import LEAN, ROOT, call_batch_bank, encode_transaction
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from register_deque import deque_program
from register_fips205 import LITERAL, byte, emit
from register_policy import PolicyOp, WordFormat, word
from register_vm import DEQUE_LEAF_VERSION, SIGSITE_SAVE, Op, hash_widths, policy_arg, policy_if, policy_op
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

    siblings = bytes.fromhex("1020304050607080")
    width = hash_widths(1, 4)

    def digest(message):
        return hashlib.sha256(message).digest()[:4]

    node = digest(bytes([6]))
    for counter in (1, 2):
        node = digest(bytes([9, counter]) + node)
    node = digest(bytes([9, 0, 1]) + node)
    node = digest(bytes([9, 1, 0]) + siblings[:4] + node)
    root = digest(bytes([9, 2, 0]) + node + siblings[4:])
    merkle = (emit(Op.HASH, 0, 4, 1, byte(6))
              + emit(Op.CHAIN, 1, 0, byte(1), 3, width, 1, byte(9))
              + emit(Op.PATH, 2, byte(9), byte(1), 128 + 2, width, 1)
              + emit(Op.VERIFY_EQUAL, 2, LITERAL, len(root), *root))
    yield "hash-chain-path", deque_program([], merkle), siblings, siblings[:-1] + bytes([siblings[-1] ^ 1])

    # Both counts form complete instructions. Only the selected arm pays
    # for its selectors and enforces the execution limit of 64 segments.
    count_limit = emit(Op.JOIN, 1, 64, *([byte(1)] * 64))
    above_limit = emit(Op.JOIN, 1, 65, *([byte(1)] * 65))
    choose_count = policy_arg(0) + policy_if(0, above_limit, count_limit)
    yield "join-segment-limit", deque_program([], choose_count), b"\x00", b"\x01\x01"

    yield "call-batch-bank", call_batch_bank(), b"ab", b"ac"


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
        expected = case["expected"]
        for label, (binary, *flags) in modes.items():
            for stream, reject in ((good, False), (changed, True)):
                data = encode_transaction({**case, "streamHex": stream.hex()}, reject=reject)
                subprocess.run([binary, "1", "--transaction", *flags], input=data, check=True,
                               stdout=subprocess.DEVNULL)
            print(f"{label}: {name} accepted with {expected['remaining']} remaining, "
                  "changed witness rejected", flush=True)


if __name__ == "__main__":
    main()
