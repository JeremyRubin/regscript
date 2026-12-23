"""Replay the packed BIP vectors against the native verifier and Python."""

from contextlib import closing
from pathlib import Path
import sys

from conformance import Differential
from fips205_adapter import generate_keypair, has_slh_dsa, sign
from register_fips205 import initial_stack, packed_verifier
from fips205_spend import make_p2mr_transaction
from register_vm import DEQUE_LEAF_VERSION, PackedMachine, RegisterResult
from script_vm import ScriptFailure
from test_register_packed import examples


def reference(program, stack, control, *, sighash_context, compute_ticks, **kwargs):
    leaf = sighash_context.authenticate_leaf(program, control)
    vm = PackedMachine(stack, sighash_context, leaf, None, compute_ticks, research=False)
    vm.execute(program)
    return RegisterResult(compute_ticks - vm.budget, vm.budget, vm.dispatched, vm.calls, vm.blocks)


def replay(check):
    check.reference = reference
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
    if check.accepted + check.rejected != 83:
        raise AssertionError("unexpected BIP vector count")
    print(f"BIP examples: {check.accepted} accepted, {check.rejected} rejected")


def signed_examples(check):
    if not has_slh_dsa():
        print("Skipping signed examples because OpenSSL lacks SLH-DSA")
        return
    private, public = generate_keypair()
    for opening in ("witness", "embedded", "reconstructed"):
        code = packed_verifier(public, opening=opening)
        tx = make_p2mr_transaction(code, leaf_version=DEQUE_LEAF_VERSION)
        signature = sign(private, tx.context.digest(code, 0xffffffff))
        stream = b"".join(initial_stack(signature, public)) if opening == "witness" else signature
        receipt = check.execute(code, [stream], tx.control_block, sighash_context=tx.context,
                                compute_ticks=33476)
        print(opening, len(code), receipt)
        altered = stream[:-1] + bytes([stream[-1] ^ 1])
        try:
            check.execute(code, [altered], tx.control_block, sighash_context=tx.context,
                          compute_ticks=33476)
        except ScriptFailure:
            continue
        raise AssertionError("accepted altered SLH-DSA opening")


if __name__ == "__main__":
    with closing(Differential(Path(sys.argv[1]), False, False)) as check:
        replay(check)
        signed_examples(check)
