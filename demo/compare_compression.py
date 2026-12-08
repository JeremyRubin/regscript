"""Compare self-contained encodings and optionally sign spends under each codec."""

import argparse
import json

from compact_fips205 import compile_verifier, initial_stack
from fips205_adapter import generate_keypair, sign, verify
from fips205_reference import trace_verify
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from inline_repeat import expand, preflight
from literal_macros import decode_macros, encode_macros
from local_copy import decode_copy, encode_copy
from script_vm import execute, witness_size


def encodings(compiled):
    script = compiled.encoded_script
    yield "repeat", 0xc2, script, lambda e, limit: e
    yield "literal macros + repeat", 0xc4, encode_macros(script), decode_macros
    yield "prior-byte copies + repeat", 0xc6, encode_copy(script), decode_copy


def decode_leaf(outer, decode, w):
    # Charge both intermediate storage and final expansion to physical bytes.
    if len(outer) > w:
        raise ValueError("encoded leaf exceeds physical witness")
    limit = w + len(outer)
    inner = decode(outer, limit=limit)
    if preflight(inner, w) > limit:
        raise ValueError("outer leaf expansion exceeds allowance")
    return expand(inner, w)


def compare(public_key, private_key=None):
    compiled = compile_verifier(public_key)
    reports = {}
    for name, version, outer, decode in encodings(compiled):
        report = {"encoded": len(outer), "expanded": len(compiled.expanded_script)}
        reports[name] = report
        if private_key is None:
            assert decode_leaf(outer, decode, 4_000_000) == compiled.expanded_script
            continue
        # Reserve a common allowance before signing. Changing the annex
        # here would change the sighash, signature, and WOTS round count.
        annex = b"\x50" + bytes(16383)
        tx = make_p2mr_transaction(outer, annex, leaf_version=version)
        message = tx.context.digest(outer, 0xffffffff)
        signature = sign(private_key, message)
        trace = trace_verify(public_key, message, signature)
        assert trace.valid and verify(public_key, message, signature)
        args = initial_stack(trace, public_key)
        witness = [*args, outer, tx.control_block, annex]
        w = witness_size(witness)
        program = decode_leaf(outer, decode, w)
        assert program == compiled.expanded_script
        result = execute(program, args, witness_items=witness,
                         committed_script=outer, sighash_context=tx.context)
        assert result.stack == (b"\x01",) and not result.success_by_op_success
        report.update(witness=w, work=result.budget_spent, annex_bytes=len(annex))
    return reports


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sign", action="store_true", help="sign fresh transactions in OpenSSL")
    if parser.parse_args().sign:
        private, key = generate_keypair()
    else:
        private = None
        vector = load_vector("studies/compact_fips205_spend.json")
        key = bytes.fromhex(vector["public_key_hex"])
    print(json.dumps(compare(key, private), indent=2))
