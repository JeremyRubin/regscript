"""Generate or replay a P2MR Register Script spend using a registered or explicit curve."""

import argparse
import json
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace

import finney384
import p521
from compare_fips205 import funding_annex
from curves.curve_registry import DEFAULT_DOMAIN, NAMED_DOMAINS, P521, REGISTRY, SECP256K1
from curves.custom_domain import decode_domain
from curves.fixture_signer import WideFixtureSigner, bip340
from finney_spend import TEST_SECRET, _receipt, _work_quote
from fips205_spend import make_p2mr_transaction
from inline_repeat import compact_size
from register_deque import deque_program
from register_encoding import constant, load_builtin_curve, schnorr_verify
from register_fips205 import emit
from register_vm import BLOCK_COMPUTE_LIMIT, TICKS_PER_CU
from register_vm import register_witness_for_work, register_work_budget, DEQUE_LEAF_VERSION, STACK_LEAF_VERSION, Op, PolicyOp, execute_register, policy_const, policy_op
from curves.schnorr import equation_cost
from script_vm import ScriptFailure, serialize_witness, witness_size
from witness_stream import pack_stream


HERE = Path(__file__).resolve().parent


def descriptor(profile):
    return bytes.fromhex(json.loads((HERE / "domains.json").read_text())[profile])


WIDE_SIGNERS = {
    "finney384": WideFixtureSigner(finney384, descriptor("finney384"), b"RegisterScript/BIP340SCHNORR/Finney384"),
    "p521": WideFixtureSigner(p521, descriptor("p521"), b"RegisterScript/BIP340SCHNORR/P521"),
}


def compile_program(domain_or_id, public_x, *, packed=False):
    """Compile a fixed-key transaction check over the selected curve."""
    if domain_or_id is None:
        domain = DEFAULT_DOMAIN
        load = b""
    elif isinstance(domain_or_id, int):
        domain = NAMED_DOMAINS.get(domain_or_id)
        if domain is None:
            raise ValueError("unassigned curve ID in signing program")
        load = (load_builtin_curve(domain_or_id) if packed else
                policy_op(PolicyOp.LOADCURVE, 0) + b"\x00" + compact_size(domain_or_id))
    else:
        domain = decode_domain(domain_or_id, lambda _: None)
        load = (b"\x55" if packed else policy_op(PolicyOp.LOADCURVE, 0)) + domain_or_id
    if len(public_x) != domain.width:
        raise ValueError("curve and public-key widths differ")
    key, signature, message, valid = range(4)
    return b"".join((
        load, (constant if packed else policy_const)(key, public_x), emit(Op.READ, signature, 2 * domain.width),
        emit(Op.SIGHASH, message, 0),
        schnorr_verify(key, signature, message) if packed else (
            policy_op(PolicyOp.BIP340SCHNORR, valid, key, signature, message)
            + policy_op(PolicyOp.VERIFY, 0, valid)),
    ))


def make_spend(curve, public, code, annex, signature=None, *, secret=TEST_SECRET, leaf_version=STACK_LEAF_VERSION):
    tx = make_p2mr_transaction(code, annex, leaf_version=leaf_version, output_scriptpubkey=None)
    message = tx.context.digest(code, 0xffffffff)
    if signature is None:
        signature = curve.sign(secret, message)
    if not curve.verify(public, message, signature):
        raise ValueError("independent verifier rejected the transaction signature")
    return tx, message, signature, pack_stream(signature)


class BIP340:
    """Adapt the repository's BIP 340 reference signer to the transaction runner."""

    WIDTH = 32
    PROFILE = b"BIP0340/secp256k1"

    @staticmethod
    def public_key(secret):
        return bip340.pubkey_gen(bip340.bytes_from_int(secret))

    @staticmethod
    def sign(secret, message):
        return bip340.schnorr_sign(message, bip340.bytes_from_int(secret), bytes(32))

    @staticmethod
    def verify(public, message, signature):
        return bip340.schnorr_verify(message, public, signature)


def inputs(profile, *, packed=False):
    if profile in WIDE_SIGNERS:
        curve = WIDE_SIGNERS[profile]
        public = curve.public_key(TEST_SECRET)
        domain = descriptor(profile)
        return curve, public, compile_program(domain, public, packed=packed), domain, TEST_SECRET
    if profile in ("explicit-secp256k1", "named-secp256k1"):
        curve, curve_id = BIP340, SECP256K1
        secret = int.from_bytes(sha256(TEST_SECRET.to_bytes(48, "big")).digest(), "big")
    elif profile in ("named-p521", "default-p521"):
        curve, curve_id = WIDE_SIGNERS["p521"], P521
        secret = TEST_SECRET
    else:
        raise ValueError(f"unknown profile {profile}")
    if profile.startswith("named-"):
        selector = curve_id
    elif profile == "default-p521":
        selector = None
    else:
        selector = REGISTRY[curve_id]
    public = curve.public_key(secret)
    code = compile_program(selector, public, packed=packed)
    return curve, public, code, selector, secret


def flat_receipts():
    return (json.loads((HERE / "receipts.json").read_text())
            | json.loads((HERE / "named_receipts.json").read_text()))


def deque_spend(profile):
    """Sign a depth-one leaf with a committed allowance when its default is too small."""
    curve, public, body, _, secret = inputs(profile, packed=True)
    code = deque_program([], body)
    tx, _, signature, items = make_spend(curve, public, code, None, secret=secret, leaf_version=DEQUE_LEAF_VERSION)
    # Meter the signed packed program before choosing a contribution.
    quote = execute_register(code, items, tx.control_block, sighash_context=tx.context,
                             compute_ticks=BLOCK_COMPUTE_LIMIT * TICKS_PER_CU)
    balance = register_work_budget(witness_size([*items, code, tx.control_block]))
    if quote.budget_spent <= balance:
        return code, signature, tx
    work = quote.budget_spent - (len(code) + 7) // 8
    while work + (len(code) + 7) // 8 > balance:
        # The header can grow the decoded entry charge at an eight-byte boundary.
        contribution = (work + (len(code) + 7) // 8 + 3) // 4
        code = deque_program([], body, contribution=contribution)
        balance = 4 * contribution
    tx, _, signature, _ = make_spend(curve, public, code, None, secret=secret, leaf_version=DEQUE_LEAF_VERSION)
    return code, signature, tx


def deque_receipt(profile):
    program, signature, tx = deque_spend(profile)
    annex = tx.context.annex
    items = [signature, program, tx.control_block] + ([annex] if annex else [])
    witness = serialize_witness(items)
    result = execute_register(program, [signature], tx.control_block, sighash_context=tx.context, annex=annex)
    raw_tx = tx.serialize(witness)
    physical_weight = 3 * len(tx.serialize()) + len(raw_tx)
    allowance = (result.budget_spent + result.budget_remaining) // 4
    return {
        "profile": profile, "leaf_version": tx.context.leaf_version, "program": program.hex(),
        "signature": signature.hex(), "sighash": tx.context.digest(program, 0xffffffff).hex(),
        "witness_sha256": sha256(witness).hexdigest(), "wtxid": sha256(sha256(raw_tx).digest()).digest()[::-1].hex(),
        "program_bytes": len(program), "stream_bytes": len(signature), "annex_bytes": len(annex or b""),
        "witness_bytes": len(witness), "physical_weight": physical_weight,
        "allowance_cu": allowance,
        "effective_weight": physical_weight + max(0, allowance - 164 - len(witness)),
        "work": result.budget_spent, "remaining_work": result.budget_remaining,
    }


def measure(profile, record=None):
    curve, public, code, domain, secret = inputs(profile)
    return measure_program(curve, public, code, domain, record, secret=secret)


def measure_program(curve, public, code, selector, record=None, *, secret=TEST_SECRET):
    natural_tx, _, _, natural_args = make_spend(curve, public, code, None, secret=secret)
    natural_items = [*natural_args, code, natural_tx.control_block]
    natural = witness_size(natural_items)
    quoted = _work_quote(code, natural_args, natural_tx)
    annex = funding_annex(natural_items, register_witness_for_work(quoted))
    if annex is not None:
        try:
            execute_register(code, natural_args, natural_tx.control_block, sighash_context=natural_tx.context)
        except ScriptFailure as error:
            if str(error) != "register work budget exhausted":
                raise
        else:
            raise AssertionError("unfunded transaction unexpectedly passed")
    signature = None if record is None else bytes.fromhex(record["signature"])
    spend = make_spend(curve, public, code, annex, signature, secret=secret)
    result = _receipt(SimpleNamespace(bits=0, public=public), code, *spend, profile=curve.PROFILE)
    del result["window_bits"]

    domain_debits = []
    if isinstance(selector, bytes):
        wire = selector
        domain = decode_domain(wire, domain_debits.append)
    else:
        curve_id = P521 if selector is None else selector
        wire = REGISTRY[curve_id]
        domain = NAMED_DOMAINS[curve_id]
    result.update({
        "domain_sha256": sha256(wire).hexdigest(), "domain_bytes": len(wire),
        "domain_validation_work": sum(domain_debits),
        "load_work": 1 + sum(domain_debits) if selector is not None else 0,
        "schnorr_work": 1 + equation_cost(domain),
        "unpadded_witness_bytes": natural,
        "unpadded_transaction_weight": len(natural_tx.serialize()) * 4 + natural + 2,
        "unpadded_work_allowance": register_work_budget(natural),
    })
    if result["work"] != quoted:
        raise AssertionError("a different signature changed the fixed execution charge")
    if record is not None and record != result:
        raise ValueError("reconstructed spend differs from receipt")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    receipts = flat_receipts()
    parser.add_argument("profile", choices=receipts)
    parser.add_argument("--flat-pricing", action="store_true", help="replay the historical 0xe8 pricing receipt")
    parser.add_argument("--generate", action="store_true", help="sign again when replaying a flat pricing receipt")
    args = parser.parse_args()
    if args.flat_pricing:
        receipt = measure(args.profile, None if args.generate else receipts[args.profile])
    else:
        receipt = deque_receipt(args.profile)
    print(json.dumps(receipt, indent=2))
