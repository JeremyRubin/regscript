"""Replay full register-leaf signatures using packed sequential witness input."""

import argparse
from hashlib import sha256
import json

from compare_fips205 import funding_annex
from fips205_adapter import generate_keypair, sign, verify
from fips205_reference import WOTS_CHAINS, XMSS_LAYERS, trace_verify
from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from register_fips205 import deque_verifier, initial_stack, program, stack_program
from register_vm import (
    DEQUE_LEAF_VERSION, MAP_LEAF_VERSION, PAGE_PRICED_LEAF_VERSION, SCALAR_LEAF_VERSION, STACK_LEAF_VERSION,
    STREAM_LEAF_VERSION, Op, execute_register,
)
from script_vm import ScriptFailure, serialize_witness, witness_size
from witness_stream import pack_pages, pack_stream


FLAT_FIPS_FIXED_WORK = 3_886
MAX_WOTS_ROUNDS = 3_570
FIPS_FIXED_WORK = 2_933
# Each 15-round chain adds at most ceil(5 * 14 / 8) fragment ticks.
FIPS_MAX_WORK = FIPS_FIXED_WORK + 2 * MAX_WOTS_ROUNDS + 9 * XMSS_LAYERS * WOTS_CHAINS


def witness_stream(public_key, signature):
    """Archived flat layouts prefix the signature with 128 bytes of metadata."""
    return b"".join(initial_stack(signature, public_key))


def _measure(public_key, code, tx, signature, *, research=False):
    annex = tx.context.annex
    message = tx.context.digest(code, 0xffffffff)
    trace = trace_verify(public_key, message, signature)
    if not trace.valid:
        raise ValueError("invalid signed register stream vector")
    stream = signature if tx.context.leaf_version == DEQUE_LEAF_VERSION else witness_stream(public_key, signature)
    args = pack_pages(stream) if research else pack_stream(stream)
    items = [*args, code, tx.control_block]
    witness = serialize_witness(items + ([annex] if annex is not None else []))
    result = execute_register(code, args, tx.control_block, sighash_context=tx.context,
                              annex=annex, research=research)
    if tx.context.leaf_version == DEQUE_LEAF_VERSION and (
            result.hash_calls, result.hash_compression_blocks) != (trace.hash_calls, trace.sha256_blocks):
        raise ValueError("SHA-256 counts differ from the FIPS reference")
    measurements = {
        "program_bytes": len(code), "witness_bytes": len(witness),
        "dispatches": result.decoded_positions,
        "rounds": trace.wots_rounds, "work": result.budget_spent, "remaining": result.budget_remaining,
    }
    if research:
        measurements["witness_pages"] = len(args)
    else:
        measurements["stream_bytes"] = len(stream)
        rounds, active = trace.wots_chain_counts(XMSS_LAYERS)
        measurements["active_chains"] = active
        if rounds != trace.wots_rounds:
            raise ValueError("WOTS+ digit counts differ from the traced hash rounds")
    return measurements, items, sha256(witness).hexdigest()


def replay(public_key, sample, *, leaf_version=STREAM_LEAF_VERSION):
    """Replay an archived layout, including its original instruction set."""
    if leaf_version == STACK_LEAF_VERSION:
        code = stack_program(public_key, indexed_digits=True)
    else:
        wots_op = {SCALAR_LEAF_VERSION: Op.CHAIN, MAP_LEAF_VERSION: Op.MAP}.get(leaf_version, Op.CHAINS)
        code = program(public_key, wots_op=wots_op)
    return _replay_program(public_key, code, sample, leaf_version, research=True)


def _replay_program(public_key, code, sample, leaf_version, *, research=False):
    length = sample["annex_bytes"]
    annex = b"\x50" + bytes(length - 1) if length else None
    tx = make_p2mr_transaction(code, annex, leaf_version=leaf_version)
    if tx.context.digest(code, 0xffffffff).hex() != sample["sighash_hex"]:
        raise ValueError("invalid signed register stream vector: sighash mismatch")
    measurements, _, digest = _measure(public_key, code, tx, bytes.fromhex(sample["signature_hex"]),
                                       research=research)
    if digest != sample["witness_sha256"]:
        raise ValueError("serialized witness differs from signed vector")
    return measurements


def replay_bip(vector, name="funded"):
    """Execute a signed example of the published verifier."""
    public_key = bytes.fromhex(vector["public_key_hex"])
    code = deque_verifier(public_key)
    if code.hex() != vector["program_hex"]:
        raise ValueError("BIP program differs from the Pure SHA2-128s verifier")
    sample = vector[name]
    measurements = _replay_program(public_key, code, sample, DEQUE_LEAF_VERSION)
    if any(value != sample[field] for field, value in measurements.items()):
        raise ValueError("BIP spend measurements differ from the signed vector")
    return measurements


def make_bip_vector():
    private, key = generate_keypair()
    code = deque_verifier(key)
    vector = {"public_key_hex": key.hex(), "program_hex": code.hex()}
    for name, size in (("funded", 6689), ("unpadded", 0)):
        annex = b"\x50" + bytes(size - 1) if size else None
        tx = make_p2mr_transaction(code, annex, leaf_version=DEQUE_LEAF_VERSION)
        digest = tx.context.digest(code, 0xffffffff)
        signature = sign(private, digest)
        if not verify(key, digest, signature):
            raise ValueError("OpenSSL signature verification failed")
        measurements, _, witness_hash = _measure(key, code, tx, signature)
        vector[name] = dict(annex_bytes=size, sighash_hex=digest.hex(),
                            signature_hex=signature.hex(), witness_sha256=witness_hash, **measurements)
    return vector


def _sign_stack(private, key, code, annex, *, research):
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION)
    message = tx.context.digest(code, 0xffffffff)
    signature = sign(private, message)
    if not verify(key, message, signature):
        raise ValueError("OpenSSL signature verification failed")
    measurements, items, _ = _measure(key, code, tx, signature, research=research)
    return measurements, items


def compare_stack():
    """Sign both scalar layouts on one key, funding the largest possible round count."""
    private, key = generate_keypair()
    reports = {}
    for name, indexed in (("explicit_slice", False), ("indexed_operand", True)):
        code = stack_program(key, indexed_digits=indexed)
        if indexed:
            probe, items = _sign_stack(private, key, code, b"\x50" + bytes(16383), research=True)
            fixed = probe["work"] - 3 * probe["rounds"]
            max_work = fixed + 3 * 3570
            annex = funding_annex(items, max_work - 50)
        else:
            fixed = FLAT_FIPS_FIXED_WORK
            max_work = fixed + MAX_WOTS_ROUNDS + XMSS_LAYERS * WOTS_CHAINS
            annex = None
        report, items = _sign_stack(private, key, code, annex, research=indexed)
        variable = 3 * report["rounds"] if indexed else report["rounds"] + report["active_chains"]
        if report["work"] != fixed + variable:
            raise ValueError("funded witness has unexpected work tariff")
        reports[name] = dict(report, fixed_work=fixed, max_work=max_work,
                             natural_witness_bytes=witness_size(items), annex_bytes=len(annex or b""))
    return reports


def sample_page_pricing(count):
    """Sign the same unpadded message repeatedly and test its actual budget."""
    if count < 1:
        raise ValueError("sample count must be positive")
    private, key = generate_keypair()
    code = program(key)
    tx = make_p2mr_transaction(code, leaf_version=PAGE_PRICED_LEAF_VERSION)
    message = tx.context.digest(code, 0xffffffff)
    funded = 0
    rounds = []
    for _ in range(count):
        signature = sign(private, message)
        trace = trace_verify(key, message, signature)
        if not trace.valid:
            raise ValueError("invalid OpenSSL signature")
        rounds.append(trace.wots_rounds)
        try:
            execute_register(code, pack_pages(witness_stream(key, signature)), tx.control_block,
                             sighash_context=tx.context, research=True)
        except ScriptFailure as error:
            if str(error) != "register work budget exhausted":
                raise
        else:
            funded += 1
    return {"signatures": count, "accepted_without_annex": funded,
            "minimum_rounds": min(rounds), "maximum_rounds": max(rounds)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bip", action="store_true", help="replay the published BIP example (default)")
    mode.add_argument("--stream", action="store_true", help="replay the earlier stream-priced experiment")
    mode.add_argument("--per-page", action="store_true", help="replay the one-unit-per-page tariff")
    mode.add_argument("--map", action="store_true", help="replay MAP(CHAIN) with page-priced reads")
    mode.add_argument("--stack", action="store_true", help="replay the funded scalar register/stack spend")
    mode.add_argument("--sign-stack", action="store_true", help="sign and verify both scalar stack layouts")
    mode.add_argument("--sample-page-pricing", type=int, metavar="COUNT",
                      help="sample fresh unpadded spends under page pricing using OpenSSL")
    args = parser.parse_args()
    if args.sign_stack:
        report = compare_stack()
    elif args.sample_page_pricing is not None:
        report = sample_page_pricing(args.sample_page_pricing)
    elif args.stack or args.map or args.per_page or args.stream:
        if args.stack:
            filename, version = "studies/register_stack_spend.json", STACK_LEAF_VERSION
        elif args.map:
            filename, version = "studies/register_map_spends.json", MAP_LEAF_VERSION
        elif args.per_page:
            filename, version = "studies/register_page_priced_spends.json", PAGE_PRICED_LEAF_VERSION
        else:
            filename, version = "studies/register_stream_spends.json", STREAM_LEAF_VERSION
        vector = load_vector(filename)
        key = bytes.fromhex(vector["public_key_hex"])
        names = ("funded",) if args.stack else ("natural", "funded")
        report = {name: replay(key, vector[name], leaf_version=version) for name in names}
    else:
        vector = load_vector("fips205_deque_spend.json")
        report = {name: replay_bip(vector, name) for name in ("funded", "unpadded")}
    print(json.dumps(report, indent=2))
