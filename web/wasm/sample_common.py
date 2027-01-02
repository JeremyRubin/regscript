"""Export public replay data from the signed suite vectors for GitHub Pages."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

DEMO = Path(__file__).resolve().parents[2] / "demo"
sys.path.insert(0, str(DEMO))

from fips205_spend import P2mrTransaction
from inline_repeat import compact_size, read_compact_size
from p2mr_hybrid_signatures import tapleaf
from register_vm import DEQUE_LEAF_VERSION, execute_register
from script_vm import SighashContext, serialize_witness, tagged_hash


def assemble_program(source):
    """Use the same assembly grammar as the browser editor."""
    compiler = """
        import {readFileSync} from 'node:fs';
        import {assemble} from './editor/assembly.mjs';
        process.stdout.write(assemble(readFileSync(0, 'utf8'), 0xda));
    """
    return subprocess.run(["node", "--input-type=module", "-e", compiler], input=source.encode(),
                          stdout=subprocess.PIPE, cwd=Path(__file__).resolve().parents[1], check=True).stdout


def context_for(tx):
    ctx = tx.context
    return {
        "version": ctx.version, "lockTime": ctx.lock_time,
        "sequence": int.from_bytes(ctx.input_sequence, "little"),
        "outpointHex": ctx.input_outpoint.hex(), "inputAmount": str(ctx.input_amount),
        "spentScriptHex": ctx.input_scriptpubkey.hex(),
        "outputHex": (tx.serialized_output + b"".join(tx.additional_outputs)).hex(),
        "controlHex": tx.control_block.hex(), "annexHex": (ctx.annex or b"").hex(),
    }


def branch(left, right):
    return tagged_hash(b"TapBranch", b"".join(sorted((left, right))))


def spending_tx(code, path, outpoint, amount, output, *, additional_outputs=(), lock_time=0, sequence=0xfffffffd):
    root = tapleaf(code)
    for sibling in path:
        root = branch(root, sibling)
    spent = b"\x52\x20" + root
    control = bytes([DEQUE_LEAF_VERSION | 1]) + b"".join(path)
    seq = sequence.to_bytes(4, "little")
    outputs = []
    for raw in (output, *additional_outputs):
        size, start = read_compact_size(raw, 8, len(raw))
        if start + size != len(raw):
            raise ValueError("expected a single serialized output")
        outputs.append((int.from_bytes(raw[:8], "little"), raw[start:]))
    context = SighashContext(
        2, lock_time, sha256(outpoint).digest(), sha256(amount.to_bytes(8, "little")).digest(),
        sha256(compact_size(len(spent)) + spent).digest(), sha256(seq).digest(),
        sha256(output + b"".join(additional_outputs)).digest(), 0, DEQUE_LEAF_VERSION,
        input_outpoint=outpoint, input_amount=amount, input_scriptpubkey=spent,
        input_sequence=seq, sha_single_output=sha256(output).digest(), outputs=tuple(outputs),
    )
    return P2mrTransaction(context, control, root, output, additional_outputs)


def txout(amount, script):
    return amount.to_bytes(8, "little") + compact_size(len(script)) + script


def vector(name):
    return json.loads((DEMO / "vectors" / (name + ".json")).read_text())


def recorded_annex(record):
    if "annex_hex" in record:
        return bytes.fromhex(record["annex_hex"]) or None
    size = record.get("annex_bytes", 0)
    return b"\x50" + bytes(size - 1) if size else None


def signed_sample(sample, program, stream, tx, expected_work, *, allow_no_dispatch=False):
    annex = tx.context.annex
    items = [stream, program, tx.control_block] + ([annex] if annex else [])
    witness = serialize_witness(items)
    if "witness_sha256" in sample:
        assert sha256(witness).hexdigest() == sample["witness_sha256"]
    if "signed_transaction_hex" in sample:
        assert tx.serialize(witness).hex() == sample["signed_transaction_hex"]
    sighash = tx.context.digest(program, 0xffffffff).hex()
    if "sighash_hex" in sample:
        assert sighash == sample["sighash_hex"]
    result = execute_register(program, [stream], tx.control_block, sighash_context=tx.context,
                              annex=annex)
    # A retired opcode may turn a stale signed fixture into structural SUCCESS.
    if not result.decoded_positions and not allow_no_dispatch:
        raise ValueError("signed example executed no instructions, check for structural SUCCESS")
    if expected_work is not None:
        assert result.budget_spent == expected_work
    return {
        "programHex": program.hex(), "streamHex": stream.hex(), "context": context_for(tx),
        "expected": {
            "spent": result.budget_spent, "remaining": result.budget_remaining,
            "dispatches": result.decoded_positions, "hashCalls": result.hash_calls,
            "hashBlocks": result.hash_compression_blocks, "witnessBytes": len(witness),
            "sighashHex": sighash,
        },
    }
