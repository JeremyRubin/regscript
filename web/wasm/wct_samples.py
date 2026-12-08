"""Replay the signed WCT, Yukon, RING and FIPS 205 examples."""

from sample_common import recorded_annex, signed_sample, vector

from fips205_spend import make_p2mr_transaction
from register_fips205 import stack_program
from register_stream import witness_stream
from register_vm import STACK_LEAF_VERSION


def _spend(filename, *, prefix_seed=False, self_transfer=True):
    record = vector(filename)
    program = bytes.fromhex(record["program_hex"])
    stream = bytes.fromhex(record["signature_hex"])
    if prefix_seed:
        stream = bytes.fromhex(record["public_seed_hex"]) + stream
    control = bytes.fromhex(record["control_block_hex"])
    tx = make_p2mr_transaction(program, recorded_annex(record), leaf_version=STACK_LEAF_VERSION,
                               sibling_hash=control[1:],
                               output_scriptpubkey=None if self_transfer else b"\x51")
    assert tx.control_block == control and tx.context.input_scriptpubkey.hex() == record["script_pubkey_hex"]
    stats = record["measurements"]
    work = stats["consumed_work"] if "consumed_work" in stats else stats["work"]
    return signed_sample(record, program, stream, tx, work)


def samples():
    fips = vector("fips205_scalar_199_spend")
    for name, profile in (("fips", "unpadded"), ("fips-funded", "funded")):
        record = fips[profile]
        key = bytes.fromhex(record.get("public_key_hex", fips["public_key_hex"]))
        program = stack_program(key)
        # The BIP's hex listing uses the key that signed the annex-funded spend.
        if profile == "funded":
            assert program.hex() == fips["program_hex"]
        stream = witness_stream(key, bytes.fromhex(record["signature_hex"]))
        tx = make_p2mr_transaction(program, recorded_annex(record), leaf_version=STACK_LEAF_VERSION)
        yield name, signed_sample(record, program, stream, tx, record["work"])

    yield "ring", _spend("layered_ring_spend")
    yield "wct", _spend("wct_compact_radix128_spend")
    yield "wct-radix64", _spend("wct_compact_spend")
    yield "wct5", _spend("yukon_wct_spend", prefix_seed=True)
    yield "yukon-fors", _spend("yukon_portable_spend", prefix_seed=True, self_transfer=False)
    yield "yukon-graph", _spend("yukon_register_spend", prefix_seed=True, self_transfer=False)
    yield "wct-fast", _spend("wct_fast_spend")
    yield "wct-cold", _spend("wct_cold_sign_spend")
