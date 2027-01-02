"""Replay authenticated bank, hash, word, positioned SIGHASH and curve spends in each VM.

Build regscript_bench with Lake and make bench in interpreter first. Pass
--nano-raw to expand the active scalar witness circuit.
"""

import argparse
import os
import subprocess

from bench_vm import LEAN, ROOT, call_batch_bank, encode_transaction, hash_chain_path
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from register_deque import deque_program
from register_encoding import branch, schnorr_verify, verify_equal
from register_fips205 import emit
from register_policy import PolicyOp, WordFormat, word
from register_encoding import policy_op
from register_vm import DEQUE_LEAF_VERSION, Op, policy_arg
from sample_common import signed_sample


def cases():
    value = 1 << 32
    fmt = WordFormat.UNSIGNED_LE
    expected = compact_size(value)
    codec = (emit(Op.READ, 0, 8)
             + policy_op(PolicyOp.PACK, 1, 0, fmt)
             + policy_op(PolicyOp.UNPACK, 2, 1, fmt)
             + policy_op(PolicyOp.PACKCOMPACT, 3, 2)
             + verify_equal(3, expected))
    yield "compact-size-64", deque_program([], codec), word(value), word(value + 1)

    # The skipped REPEAT contributes its encoded length to the position.
    skipped = emit(Op.REPEAT, 0, 255, 0)
    digest = emit(Op.SIGHASH, 0, 0x40)
    check = digest + emit(Op.READ, 1, 32) + emit(Op.VERIFY_EQUAL, 0, 1)
    program = deque_program([], policy_arg(0) + policy_op(PolicyOp.SIZE, 0, 0) + branch(0, skipped, check))
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    good = b"\x00" + tx.context.digest(program, len(program) - len(check))
    yield "position-after-empty-repeat", program, good, b"\x00" + tx.context.digest(program, 0xffffffff)
    yield "executed-empty-repeat", program, good, b"\x01\x01"

    # On this one-byte explicit domain, the witness (r=0,s=1) verifies
    # and (r=0,s=2) fails for x=0 and a 32-byte zero message.
    operands = (bytes([0x55, 1, 15, 0, 1, 0, 1, 7])
                + emit(Op.READ, 0, 1) + emit(Op.READ, 1, 2) + emit(Op.READ, 2, 32))
    valid, invalid = (bytes((0, 0, s)) + bytes(32) for s in (1, 2))
    yield "explicit-curve", deque_program([], operands + schnorr_verify(0, 1, 2)), valid, invalid
    negative = operands + schnorr_verify(0, 1, 2, expected=False)
    yield "explicit-curve-negative", deque_program([], negative), invalid, valid
    claimed = operands + emit(Op.READ, 3, 8) + schnorr_verify(0, 1, 2, expected=3)
    yield "explicit-curve-claim", deque_program([], claimed), valid + word(1), valid + word(2)

    program, siblings = hash_chain_path()
    yield "hash-chain-path", program, siblings, siblings[:-1] + bytes([siblings[-1] ^ 1])

    yield "call-batch-bank", call_batch_bank(), b"ab", b"ac"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nano-raw", action="store_true", help="also replay the complete scalar lowering")
    args = parser.parse_args()
    lean = LEAN / ".lake/build/bin/regscript_bench"
    regular = ROOT / "interpreter" / os.environ.get("BUILD", "build") / "regscript_bench"
    modes = {"Regular": [regular], "Base": [lean], "Integrated Nano": [lean, "--nano"],
             "Packed Nano": [lean, "--nano-packed"]}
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
