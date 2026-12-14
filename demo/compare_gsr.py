"""Replay the historical SHRINCS-GSR comparison with its pinned draft."""

import argparse
import json
from hashlib import sha256
from pathlib import Path
import struct
import sys

from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size, read_compact_size
from p2mr_hybrid_signatures import tapleaf
from register_vm import STACK_LEAF_VERSION, execute_register
from script_vm import ScriptFailure, serialize_witness, tagged_hash
from shrincs_gsr import CONTEXT, stateful_program, stateless_program, wots_program
from witness_stream import pack_stream


def read_gsr_fixture(row):
    """Read the single-input, single-output transactions in the pinned results."""
    tx = bytes.fromhex(row["tx_hex"])
    witness_end = len(tx) - 4
    witness_start = witness_end - row["witness_bytes"]
    count, offset = read_compact_size(tx, witness_start, witness_end)
    items = []
    for _ in range(count):
        size, offset = read_compact_size(tx, offset, witness_end)
        items.append(tx[offset:offset + size])
        offset += size
    assert offset == witness_end
    assert sha256(items[-2]).hexdigest() == row["script_sha256"]
    stripped_bytes = len(tx) - row["witness_bytes"] - 2
    assert row["tx_weight"] == 4 * stripped_bytes + 2 + row["witness_bytes"]
    if row["id"] in ("5a", "5b"):
        sig, program, control = items
        # The OP_TX selector signs these fields in the fork's order, including
        # spent-output data, an empty annex and the authenticated leaf hash.
        layout = struct.Struct("<4s2sB36sB4sB")
        version, marker_flag, n_in, outpoint, script_sig_len, sequence, n_out = layout.unpack_from(tx)
        assert (marker_flag, n_in, script_sig_len, n_out) == (b"\x00\x01", 1, 0, 1)
        spent, = row["spent"]
        spk = bytes.fromhex(spent["script_pubkey"])
        leaf = tagged_hash(b"TapLeaf", bytes([control[0] & 0xfe]) + compact_size(len(program)) + program)
        preimage = (version + tx[witness_end:] + struct.pack("<I", n_in) + outpoint
                    + struct.pack("<Q", spent["amount"]) + compact_size(len(spk)) + spk + sequence
                    + struct.pack("<I", n_out) + tx[layout.size:witness_start]
                    + struct.pack("<I", 0) + compact_size(0) + leaf)
        return sig, sha256(preimage).digest()
    sig, message, _, _ = items
    return sig, message


def measure(label, code, tx, stream):
    args = pack_stream(stream)
    witness = serialize_witness([*args, code, tx.control_block])
    vm = execute_register(code, args, tx.control_block, sighash_context=tx.context)
    weight = 3 * len(tx.serialize()) + len(tx.serialize(witness))
    print(f"{label:18} {len(code):7} {len(witness):7} {weight:8} "
          f"{vm.budget_spent:6} {vm.budget_remaining:6}")
    return vm.budget_spent


def replay(checkout):
    # The reference signer and public deterministic test keys come from the
    # caller's checkout. Their code is independent of the register compiler.
    sys.path.insert(0, str(checkout / "impl"))
    import shrincs

    report = json.loads((checkout / "gsr" / "results.json").read_text())
    assert report["scheme_commit"] == "4cd63a6497a0ba7c5e99699b94d33973546d9e37"
    rows = {row["id"]: row for row in report["rows"]}
    seed = sha256(b"SHRINCS GSR secret key").digest() + sha256(b"SHRINCS GSR seed 2").digest()[:16]
    secret, public = shrincs.shrincs_keygen(seed, bytes([1, 8]))
    public_seed = bytes(range(16, 32))
    address = bytearray(b"\x07" + (5).to_bytes(8, "big") + bytes(13))
    wots_key = shrincs.wots_c_pubkey_gen(bytes(range(16)), public_seed, address.copy())
    print("register path      program witness    tx WU   work   left")
    for label in ("1b", "3b", "4a", "4b", "4c", "5a", "5b"):
        sig, message = read_gsr_fixture(rows[label])
        if label == "1b":
            assert shrincs.wots_c_pubkey_from_sig(sig, message, public_seed, address.copy()) == wots_key
            code = wots_program(public_seed, address[:9], wots_key, grind_padding=4)
        else:
            assert shrincs.shrincs_verify(message, sig, CONTEXT, public)
            code = (stateful_program(public, witness_message=True, grind_padding=4)
                    if label in ("3b", "5a") else stateless_program(public, witness_message=True))
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION, output_scriptpubkey=None)
        measure(label + " supplied", code, tx, message + sig)

    # Keep the transaction-bound comparison on its pinned SHRINCS draft.
    stateful = stateful_program(public, grind_padding=4)
    stateless = stateless_program(public)
    for name, code, sibling in (("stateful", stateful, stateless),
                                ("stateless", stateless, stateful)):
        tx = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION,
                                   sibling_hash=tapleaf(sibling, leaf_version=STACK_LEAF_VERSION),
                                   output_scriptpubkey=None)
        msg = tx.context.digest(code, 0xffffffff)
        counter = 143 if name == "stateful" else None
        sig = shrincs.shrincs_sign(msg, CONTEXT, secret, counter, bytes(16))
        assert shrincs.shrincs_verify(msg, sig, CONTEXT, public)
        work = measure(name + " bound", code, tx, sig)
        assert work <= (896 if name == "stateful" else 5567)
        # Reuse the signature on a changed payment and require Script failure.
        changed = make_p2mr_transaction(code, leaf_version=STACK_LEAF_VERSION,
                                        sibling_hash=tx.control_block[1:], output_scriptpubkey=b"\x51")
        assert changed.context.digest(code, 0xffffffff) != msg
        try:
            execute_register(code, pack_stream(sig), tx.control_block, sighash_context=changed.context)
        except ScriptFailure:
            continue
        raise AssertionError("changed transaction accepted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shrincs_gsr", type=Path, help="checkout of bitcoin-gsr/shrincs-gsr at 83ec6cc")
    replay(parser.parse_args().shrincs_gsr.resolve())
