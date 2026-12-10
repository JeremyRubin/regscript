"""Build and replay a P2MR spend using Finney-384 Schnorr with tagged SHA-256."""

import argparse
import json
from hashlib import sha256
from pathlib import Path

import finney384 as curve
from compare_fips205 import funding_annex
from finney_register import PublicTables, program, witness_stream
from fips205_spend import make_p2mr_transaction
from inline_repeat import MAX_BLOCK_WEIGHT
from register_vm import register_witness_for_work, STACK_LEAF_VERSION, _Machine, _scan_success, execute_register
from script_vm import ScriptFailure, serialize_witness, witness_size
from witness_stream import pack_stream


# Public fixture key, shared with the earlier SHA-384 spend for comparison.
TEST_SECRET = int("b5c51e409ffb5dce02608c99a60fc7fabf4400894cdb3795"
                  "0758868809ce12dd0a261b531ee218be6e9163203ab5aec5", 16)
VECTOR = Path(__file__).with_name("vectors") / "finney384_spend.json"


def _work_quote(code, stream_items, tx):
    """Meter the full VM with extra work credit to price a candidate annex.

    Only execute_register() on the final signed transaction establishes validity.
    The probe uses exactly the same instructions, tariffs and exit checks.
    """
    if _scan_success(code, 0, len(code)):
        raise ValueError("compiled Finney verifier contains a SUCCESS instruction")
    leaf = tx.context.authenticate_leaf(code, tx.control_block)
    budget = 1 << 63
    machine = _Machine(stream_items, tx.context, leaf, None, budget, research=False)
    machine.run(code, 0, len(code))
    machine.finish()
    return budget - machine.budget


def _signed(tables, code, annex, signature=None):
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION, output_scriptpubkey=None)
    digest = tx.context.digest(code, 0xffffffff)
    if signature is None:
        signature = curve.sign(TEST_SECRET, digest)
    if not curve.verify(tables.public, digest, signature):
        raise ValueError("independent Finney-384 verification failed")
    stream = witness_stream(tables, digest, signature)
    return tx, digest, signature, pack_stream(stream)


def _receipt(tables, code, tx, digest, signature, stream_items, *, profile=curve.PROFILE):
    annex = tx.context.annex
    if _scan_success(code, 0, len(code)):
        raise ValueError("compiled Finney verifier contains a SUCCESS instruction")
    checked = execute_register(code, stream_items, tx.control_block, sighash_context=tx.context, annex=annex)
    items = [*stream_items, code, tx.control_block]
    if annex is not None:
        items.append(annex)
    witness = serialize_witness(items)
    stripped = tx.serialize()
    full_tx = tx.serialize(witness)
    weight = len(stripped) * 3 + len(full_tx)
    if weight > MAX_BLOCK_WEIGHT:
        raise ValueError(f"transaction weight {weight:,} exceeds the block limit")
    return {
        "profile": profile.decode("ascii"),
        "window_bits": tables.bits, "public_key": tables.public.hex(), "sighash": digest.hex(),
        "signature": signature.hex(), "program_sha256": sha256(code).hexdigest(),
        "witness_sha256": sha256(witness).hexdigest(),
        "wtxid": sha256(sha256(full_tx).digest()).digest()[::-1].hex(),
        "program_bytes": len(code), "stream_bytes": len(stream_items[0]),
        "annex_bytes": len(annex) if annex is not None else 0, "witness_bytes": len(witness),
        "transaction_bytes": len(full_tx), "transaction_weight": weight,
        "dispatches": checked.decoded_positions, "work": checked.budget_spent,
        "remaining_work": checked.budget_remaining,
    }


def generate(bits):
    tables = PublicTables(curve.public_key(TEST_SECRET), bits)
    code = program(tables)
    if len(code) > MAX_BLOCK_WEIGHT:
        raise ValueError(f"{bits}-bit program alone is {len(code):,} bytes, exceeding the block limit")
    tx, digest, signature, stream_items = _signed(tables, code, None)
    work = _work_quote(code, stream_items, tx)
    # An annex changes the signed message. Re-sign and run the ordinary VM.
    natural = [*stream_items, code, tx.control_block]
    annex = funding_annex(natural, register_witness_for_work(work))
    if annex is None:
        return _receipt(tables, code, tx, digest, signature, stream_items)
    # Leave room for data-dependent instruction and ScriptNum costs in the
    # second signature. If it needs more, grow the annex and sign again.
    size = len(annex) + 1024
    natural_size = witness_size(natural)
    while natural_size + size < MAX_BLOCK_WEIGHT:
        annex = b"\x50" + bytes(size - 1)
        tx, digest, signature, stream_items = _signed(tables, code, annex)
        try:
            return _receipt(tables, code, tx, digest, signature, stream_items)
        except ScriptFailure as error:
            if str(error) != "register work budget exhausted":
                raise
            size += max(1024, size // 100)
    raise ValueError(f"{bits}-bit windows: probe work {work:,}, program {len(code):,} bytes; "
                     "annex exceeds the block limit")


def replay(record):
    tables = PublicTables(bytes.fromhex(record["public_key"]), record["window_bits"])
    code = program(tables)
    length = record["annex_bytes"]
    annex = b"\x50" + bytes(length - 1) if length else None
    tx, digest, signature, stream_items = _signed(tables, code, annex, bytes.fromhex(record["signature"]))
    actual = _receipt(tables, code, tx, digest, signature, stream_items)
    if actual != record:
        raise ValueError("recomputed Finney-384 spend differs from recorded measurements")
    return actual


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--window-bits", type=int, choices=(8, 16), default=16)
    args = parser.parse_args()
    result = generate(args.window_bits) if args.generate else replay(json.loads(VECTOR.read_text()))
    print(json.dumps(result, indent=2))
