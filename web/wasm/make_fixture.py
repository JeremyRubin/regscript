"""Export public replay data from the signed suite vectors for GitHub Pages."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

DEMO = Path(__file__).resolve().parents[2] / "demo"
sys.path.insert(0, str(DEMO))

from fips205_spend import make_p2mr_transaction
from register_fips205 import initial_stack, stack_program
from register_vm import Op, PolicyOp, STACK_LEAF_VERSION, execute_register, policy_const, policy_op
from script_vm import serialize_witness


def context_for(tx):
    ctx = tx.context
    return {
        "version": ctx.version, "lockTime": ctx.lock_time,
        "sequence": int.from_bytes(ctx.input_sequence, "little"),
        "outpointHex": ctx.input_outpoint.hex(), "inputAmount": str(ctx.input_amount),
        "spentScriptHex": ctx.input_scriptpubkey.hex(), "outputHex": tx.serialized_output.hex(),
        "controlHex": tx.control_block.hex(), "annexHex": (ctx.annex or b"").hex(),
    }


def vector(name):
    return json.loads((DEMO / "vectors" / (name + ".json")).read_text())


def export(name):
    annex = None
    if name == "fips":
        sample = vector("fips205_scalar_199_spend")["unpadded"]
        public_key = bytes.fromhex(sample["public_key_hex"])
        program = stack_program(public_key)
        stream = b"".join(initial_stack(bytes.fromhex(sample["signature_hex"]), public_key))
        tx = make_p2mr_transaction(program, leaf_version=STACK_LEAF_VERSION)
        expected_work = sample["work"]
    elif name in ("p521", "secp256k1"):
        receipts = json.loads((DEMO / "curves/named_receipts.json").read_text())
        record = receipts["default-p521" if name == "p521" else "named-secp256k1"]
        public = bytes.fromhex(record["public_key"])
        stream = bytes.fromhex(record["signature"])
        # Fixed-key template in register-curves.md. The default P-521 spend
        # omits LOADCURVE. Validate all assembled bytes against the receipt.
        load = b"" if name == "p521" else policy_op(PolicyOp.LOADCURVE, 0) + bytes((0, 0))
        program = (load + policy_const(0, public) + bytes((Op.READ << 4 | 1, len(stream)))
                   + bytes((Op.SIGHASH << 4 | 2, 0))
                   + policy_op(PolicyOp.BIP340SCHNORR, 3, 0, 1, 2)
                   + policy_op(PolicyOp.VERIFY, 0, 3))
        assert sha256(program).hexdigest() == record["program_sha256"]
        tx = make_p2mr_transaction(program, leaf_version=STACK_LEAF_VERSION, output_scriptpubkey=None)
        sample = {"witness_sha256": record["witness_sha256"], "sighash_hex": record["sighash"]}
        expected_work = record["work"]
    else:
        sample = vector({"ring": "layered_ring_spend", "wct": "wct_compact_radix128_spend"}[name])
        program = bytes.fromhex(sample["program_hex"])
        stream = bytes.fromhex(sample["signature_hex"])
        control = bytes.fromhex(sample["control_block_hex"])
        annex = bytes.fromhex(sample.get("annex_hex", "")) or None
        tx = make_p2mr_transaction(program, annex, leaf_version=STACK_LEAF_VERSION,
                                   sibling_hash=control[1:], output_scriptpubkey=None)
        assert tx.context.input_scriptpubkey.hex() == sample["script_pubkey_hex"]
        expected_work = sample["measurements"]["consumed_work"]
    items = [stream, program, tx.control_block] + ([annex] if annex else [])
    witness = serialize_witness(items)
    assert sha256(witness).hexdigest() == sample["witness_sha256"]
    if "signed_transaction_hex" in sample:
        assert tx.serialize(witness).hex() == sample["signed_transaction_hex"]
    assert tx.context.digest(program, 0xffffffff).hex() == sample["sighash_hex"]
    result = execute_register(program, [stream], tx.control_block, sighash_context=tx.context, annex=annex)
    assert result.budget_spent == expected_work
    return {
        "programHex": program.hex(), "streamHex": stream.hex(), "context": context_for(tx),
        "expected": {
            "spent": result.budget_spent, "remaining": result.budget_remaining,
            "dispatches": result.decoded_positions, "hashCalls": result.hash_calls,
            "hashBlocks": result.hash_compression_blocks, "witnessBytes": len(witness),
            "sighashHex": sample["sighash_hex"],
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    directory = parser.parse_args().output
    directory.mkdir(parents=True, exist_ok=True)
    for profile in ("fips", "ring", "wct", "p521", "secp256k1"):
        (directory / (profile + ".json")).write_text(json.dumps(export(profile), indent=2) + "\n")
