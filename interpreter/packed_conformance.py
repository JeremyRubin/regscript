"""Replay the packed BIP vectors against the native verifier and Python."""

from contextlib import closing

from conformance import Differential, parse_args
from fips205_adapter import generate_keypair, has_slh_dsa, sign
from register_deque import deque_program
from register_encoding import branch, constant, digits, schnorr_verify, verify, verify_equal, zeros
from register_fips205 import declared_verifier, deque_verifier
from fips205_spend import make_p2mr_transaction
from register_policy import word
from register_vm import DEQUE_LEAF_VERSION, register_work_budget
from script_vm import ScriptFailure, witness_size
from test_register_packed import examples


def replay(check):
    for code, result in examples():
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        ticks = 4096 if code.startswith(bytes.fromhex("80 80 08")) else 680
        try:
            check.execute(code, [b""], tx.control_block, sighash_context=tx.context, compute_ticks=ticks)
        except ScriptFailure:
            if not result.startswith(("Fail", "Reject")):
                raise
        else:
            if result.startswith(("Fail", "Reject")):
                raise AssertionError(code.hex())
    if check.accepted + check.rejected != 114:
        raise AssertionError("unexpected BIP vector count")
    print(f"BIP examples: {check.accepted} accepted, {check.rejected} rejected")


def explicit_curves(check):
    # The scanner must skip the complete parameter payload even when
    # bytes in the domain look like SUCCESS or other instructions.
    opaque = bytes.fromhex("55 01 f0 b1 23 ff 50 f0")
    valid = bytes.fromhex("55 01 0f 00 01 00 01 07")
    cases = [
        (valid, True),
        (branch(0x10, opaque), True),
        (opaque, False),
        (branch(0x10, opaque[:-1]), False),
    ]
    # Exercise both sides of the native word/limb boundary. Only load
    # the domain here. The equation y² = x³ - 2x contains (2, 2).
    for width in (4, 5):
        p = (1 << (8 * width - 1)) - 1
        for x, y, accepted in ((2, 2, True), (2, 3, False), (p, 0, False)):
            fields = (p, p - 2, 0, x, y, p + 1)
            domain = bytes([0x55, width]) + b"".join(n.to_bytes(width, "big") for n in fields)
            cases.append((domain, accepted))
    for body, accepted in cases:
        code = deque_program([], body + verify(0x11))
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        try:
            receipt = check.execute(code, [b""], tx.control_block, sighash_context=tx.context,
                                    compute_ticks=4096)
        except ScriptFailure:
            if accepted:
                raise
        else:
            if not accepted or receipt.decoded_positions != 2:
                raise AssertionError((body.hex(), receipt))


def schnorr_expectations(check):
    domain = bytes.fromhex("55 01 0f 00 01 00 01 07")
    valid, invalid = bytes.fromhex("00 01"), bytes.fromhex("00 02")
    for expected, claim, signature, accepted in [
        (True, None, valid, True),
        (True, None, invalid, False),
        (False, None, valid, False),
        (False, None, invalid, True),
        (False, None, invalid[:1], False),
        (0, word(1), valid, True),
        (0, word(0), valid, False),
        (13, word(0), invalid, True),
        (13, word(1), invalid, False),
        (13, word(2), valid, False),
        (13, b"\x01", valid, False),
        (13, b"", invalid, False),
    ]:
        body = domain + constant(1, signature)
        if claim is not None:
            body += constant(expected, claim)
        body += schnorr_verify(zeros(1), 1, zeros(32), expected=expected)
        if claim is not None:
            body += verify_equal(expected, claim)
        code = deque_program([], body)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        try:
            check.execute(code, [b""], tx.control_block, sighash_context=tx.context, compute_ticks=4096)
        except ScriptFailure:
            if accepted:
                raise
        else:
            if not accepted:
                raise AssertionError(code.hex())


def digit_fields(check):
    # At offset 255, even 64 full bytes fit in this 768-bit source.
    value = bytes(range(96))
    word = int.from_bytes(value, "big")
    for count in range(1, 65):
        for width in range(1, 9):
            offset = (count * 11 + width * 7) % 256
            end = 8 * len(value) - offset
            mask = (1 << width) - 1
            expected = bytes((word >> (end - i * width)) & mask for i in range(1, count + 1))
            code = deque_program([], constant(3, value) + digits(0, 3, offset, width, count)
                                 + verify_equal(0, expected) + verify(0x11))
            tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
            receipt = check.execute(code, [b""], tx.control_block, sighash_context=tx.context,
                                    compute_ticks=680)
            if receipt.decoded_positions != 4:
                raise AssertionError((count, width, offset, receipt))
    print("DIGITS matched all 512 count and width combinations")


def signed_examples(check, require_all):
    if not has_slh_dsa():
        if require_all:
            raise RuntimeError("signed examples require OpenSSL with SLH-DSA")
        print("Skipping signed examples because OpenSSL lacks SLH-DSA")
        return
    private, public = generate_keypair()
    for opening in ("default", "embedded", "reconstructed"):
        code = deque_verifier(public) if opening == "default" else declared_verifier(public, opening=opening)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        signature = sign(private, tx.context.digest(code, 0xffffffff))
        budget = register_work_budget(witness_size((signature, code, tx.control_block)))
        receipt = check.execute(code, [signature], tx.control_block, sighash_context=tx.context,
                                compute_ticks=budget)
        print(opening, len(code), receipt)
        altered = signature[:-1] + bytes([signature[-1] ^ 1])
        try:
            check.execute(code, [altered], tx.control_block, sighash_context=tx.context,
                          compute_ticks=budget)
        except ScriptFailure:
            continue
        raise AssertionError("accepted altered SLH-DSA signature")


if __name__ == "__main__":
    args = parse_args(__doc__)
    with closing(Differential(args.library, args.openssl, args.native_curve,
                              args.prealloc, args.off_device)) as check:
        replay(check)
        explicit_curves(check)
        schnorr_expectations(check)
        digit_fields(check)
        signed_examples(check, args.require_all)
