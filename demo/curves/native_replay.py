"""Replay a signed input with a second, native check of its actual EC operands."""

import argparse
import subprocess
from pathlib import Path
from unittest.mock import patch

import register_vm
from curves.curve_registry import REGISTRY
from script_vm import ScriptFailure
from curves.run import deque_spend, flat_receipts, inputs, make_spend
from curves.schnorr import check_bip340schnorr


def replay(binary, code, signature, tx, work, *, timed=False):
    checked = 0

    def compare(domain, public_x, signature, message, *, debit):
        nonlocal checked
        reference = check_bip340schnorr(domain, public_x, signature, message, debit=debit)
        fields = (domain.p, domain.a, domain.b, domain.gx, domain.gy, domain.n)
        descriptor = bytes([domain.width]) + b"".join(
            value.to_bytes(domain.width, "big") for value in fields
        )
        selectors = [descriptor.hex()]
        if domain.curve_id is not None:
            selectors.insert(0, f"id:{domain.curve_id}")
        else:
            selectors.extend(f"id:{number}" for number, wire in REGISTRY.items() if wire == descriptor)
        for i, selector in enumerate(selectors):
            args = [binary, selector, public_x.hex(), signature.hex(), message.hex()]
            if timed and i == 0:
                args.append("--time")
            result = subprocess.run(args, capture_output=True, text=True)
            if result.returncode != 0:
                raise RuntimeError(f"native verifier rejected the signed receipt: {result.stderr or result.stdout}")
            if timed and i == 0:
                print(result.stdout, end="")
        if not reference:
            raise ScriptFailure("reference verifier disagrees with the native result")
        checked += 1
        return True

    with patch.object(register_vm, "check_bip340schnorr", compare):
        result = register_vm.execute_register(code, [signature], tx.control_block, sighash_context=tx.context,
                                              annex=tx.context.annex)
    if checked != 1 or result.budget_spent != work:
        raise ValueError("native-checked execution differs from receipt")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("profiles", nargs="*")
    parser.add_argument("--time", action="store_true", help="time native loading and verification")
    parser.add_argument("--flat-pricing", action="store_true", help="replay the historical 0xe8 pricing receipts")
    args = parser.parse_args()

    receipts = flat_receipts()
    for profile in args.profiles or receipts:
        if profile not in receipts:
            parser.error(f"unknown profile {profile}")
        record = receipts[profile]
        if args.flat_pricing:
            curve, public, code, _, _ = inputs(profile)
            size = record["annex_bytes"]
            annex = b"\x50" + bytes(size - 1) if size else None
            tx, digest, signature, _ = make_spend(curve, public, code, annex, bytes.fromhex(record["signature"]))
            if digest.hex() != record["sighash"]:
                raise ValueError("flat transaction digest differs from its receipt")
        else:
            code, signature, tx = deque_spend(profile)
        work = record["work"]
        if not args.flat_pricing:
            work += (len(code) + 7) // 8
        replay(args.binary.resolve(), code, signature, tx, work, timed=args.time)
        print(f"{profile}: native x-only signature verified")
