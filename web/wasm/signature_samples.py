"""Export the published directory, Winternitz, hybrid and SHRINCS spends."""

from sample_common import recorded_annex, signed_sample, vector

import compact_wots
from fips205_spend import make_p2mr_transaction
from p2mr_hybrid_signatures import branch_transaction
from register_fips205 import deque_verifier
from register_stream import witness_stream as fips_stream
from register_vm import DEQUE_LEAF_VERSION


def winternitz(record):
    code = bytes.fromhex(record["program_hex"])
    stream = bytes.fromhex(record["public_seed_hex"] + record["signature_hex"])
    tx = make_p2mr_transaction(code, recorded_annex(record), leaf_version=DEQUE_LEAF_VERSION,
                               sibling_hash=bytes.fromhex(record["sibling_hex"]))
    return signed_sample(record, code, stream, tx, record["measurements"]["work"])


def samples():
    yield "wots", winternitz(vector("compact_wots_deque_spend"))
    hybrid = vector("p2mr_hybrid_deque_spend")
    public_key = bytes.fromhex(hybrid["fips_public_key_hex"])
    fips = deque_verifier(public_key)
    wots = compact_wots.deque_verifier(compact_wots.P2MR_PROFILE, bytes.fromhex(hybrid["wots_commitment_hex"]))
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
