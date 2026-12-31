"""Replay the signed WCT, Yukon, RING and FIPS 205 examples."""

from sample_common import recorded_annex, signed_sample, vector

from deque_signatures import TREES, transaction
from fips205_spend import make_p2mr_transaction
from register_fips205 import declared_verifier, deque_verifier
from register_vm import DEQUE_LEAF_VERSION


def samples():
    fips = vector("fips205_deque_spend")
    program = deque_verifier(bytes.fromhex(fips["public_key_hex"]))
    assert program.hex() == fips["program_hex"]
    for name, profile in (("fips", "unpadded"), ("fips-funded", "funded")):
        record = fips[profile]
        stream = bytes.fromhex(record["signature_hex"])
        tx = make_p2mr_transaction(program, recorded_annex(record), leaf_version=DEQUE_LEAF_VERSION)
        yield name, signed_sample(record, program, stream, tx, record["work"])

    fixed = vector("fips205_fixed_openings")
    key = bytes.fromhex(fixed["public_key_hex"])
    for opening in ("embedded", "reconstructed"):
        program = declared_verifier(key, opening=opening)
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION)
        yield "fips-" + opening, signed_sample({}, program, bytes.fromhex(fixed[opening]), tx, None)

    for name in (*TREES, "shrincs-stateful", "shrincs-stateless", "compact-slh",
                 "wots-04", "wots-05", "wots-08", "wots-0c", "wots-0e", "wots-27", "wots-28", "wots-29"):
        record = vector("deque/" + name)
        code = bytes.fromhex(record["program"])
        stream = bytes.fromhex(record["stream"])
        tx = transaction(code, bytes.fromhex(record["sibling"]), record["annex_bytes"], record["self_transfer"])
        yield name, signed_sample(record, code, stream, tx, None)
