"""Export the published directory, Winternitz, hybrid and SHRINCS spends."""

from sample_common import recorded_annex, signed_sample, vector

import compact_wots
from compact_fips205 import key_fields
from fips205_spend import make_p2mr_transaction
from p2mr_hybrid_signatures import branch_transaction
from register_fips205 import stack_program
from register_stream import witness_stream as fips_stream
from register_vm import STACK_LEAF_VERSION
from shrincs_spend import branches as shrincs_branches


def winternitz(record):
    code = bytes.fromhex(record["program_hex"])
    stream = bytes.fromhex(record["public_seed_hex"] + record["signature_hex"])
    tx = make_p2mr_transaction(code, recorded_annex(record), leaf_version=STACK_LEAF_VERSION,
                               sibling_hash=bytes.fromhex(record["sibling_hex"]))
    return signed_sample(record, code, stream, tx, record["measurements"]["work"])


def samples():
    record = vector("compact_slh_spend")
    code = bytes.fromhex(record["program_hex"])
    header = b"".join(key_fields(bytes.fromhex(record["public_key_hex"])))
    stream = header + bytes.fromhex(record["compact_signature_hex"])
    tx = make_p2mr_transaction(code, recorded_annex(record), leaf_version=STACK_LEAF_VERSION)
    yield "compact-slh", signed_sample(record, code, stream, tx, record["work"])

    for record in vector("compact_wots_spends").values():
        profile = record["profile"]
        name = "wots" if profile == compact_wots.P2MR_PROFILE else f"wots-{profile:02x}"
        yield name, winternitz(record)
    for lanes, filename in ((27, "golf_wots_27_spend"), (28, "golf_wots_28_spend"),
                            (29, "golf_wots_spend")):
        yield f"wots-{lanes}", winternitz(vector(filename))

    hybrid = vector("p2mr_hybrid_spend")
    public_key = bytes.fromhex(hybrid["fips_public_key_hex"])
    fips = stack_program(public_key)
    wots = compact_wots.program(compact_wots.P2MR_PROFILE, bytes.fromhex(hybrid["wots_commitment_hex"]))
    seed = bytes.fromhex(hybrid["wots_public_seed_hex"])
    for name, branch, code, sibling in (("hybrid-wots", "one_time", wots, fips),
                                        ("hybrid-fips", "stateless", fips, wots)):
        record = hybrid[branch]
        tx = branch_transaction(code, sibling, recorded_annex(record))
        assert tx.context.input_scriptpubkey.hex() == hybrid["script_pubkey_hex"]
        signature = bytes.fromhex(record["signature_hex"])
        stream = (compact_wots.witness_stream(compact_wots.P2MR_PROFILE, seed, signature)
                  if branch == "one_time" else fips_stream(public_key, signature))
        yield name, signed_sample(record, code, stream, tx, record["work"])

    shrincs = vector("shrincs_spend")
    for branch, code, tx in shrincs_branches(bytes.fromhex(shrincs["public_key_hex"])):
        record = shrincs[branch]
        assert tx.context.input_scriptpubkey.hex() == shrincs["script_pubkey_hex"]
        assert tx.serialize().hex() == shrincs["unsigned_transaction_hex"]
        yield f"shrincs-{branch}", signed_sample(record, code, bytes.fromhex(record["signature_hex"]),
                                                tx, record["work"])
