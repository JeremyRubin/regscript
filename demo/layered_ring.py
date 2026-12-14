"""Sign or replay the RING signature BIP's P2MR spend and its design studies."""

import argparse
from hashlib import sha256
import json

from fips205_spend import make_p2mr_transaction
from fixtures import load_vector
from layered_ring_program import RADIX16, REFERENCE, TWO_LAYER, program
from layered_ring_signer import public_root, sign
from register_vm import STACK_LEAF_VERSION
from yukon_wct import SIBLING, replay_spend


VECTOR = "layered_ring_spend.json"
PROFILES = {
    "bip": (None, VECTOR, b"layered-ring shorter verifier study v1 / word ISA"),
    "reference": (REFERENCE, "studies/layered_ring_spend.json", b"layered-ring feasibility vector / word ISA"),
    "radix16": (RADIX16, "studies/layered_ring_radix16_spend.json", b"layered-ring annex-free nibble v1 / word ISA"),
    "two-layer": (TWO_LAYER, "studies/layered_ring_two_layer_spend.json", b"layered-ring two-layer v1 / word ISA"),
}


def replay(record, study_tree=None):
    code = program(bytes.fromhex(record["ring_seed_hex"]), bytes.fromhex(record["upper_seed_hex"]),
                   bytes.fromhex(record["upper_root_hex"]), study_tree)
    stream = bytes.fromhex(record["signature_hex"])
    annex = bytes.fromhex(record["annex_hex"]) or None
    return replay_spend(code, stream, len(stream), annex=annex)


def make_vector(profile="bip"):
    study_tree, _, domain = PROFILES[profile]
    tree = study_tree or TWO_LAYER
    # Each parameter set has its own deterministic test key and public seeds.
    key = sha256(domain + b" / upper signing master").digest()
    ring_seed = sha256(domain + b" / public ring seed").digest()[:16]
    upper_seed = sha256(domain + b" / public upper seed").digest()[:16]
    root = public_root(key, upper_seed, tree)
    code = program(ring_seed, upper_seed, root, study_tree)
    annex = b"\x50" + bytes(1410) if tree == REFERENCE else None
    tx = make_p2mr_transaction(code, annex, leaf_version=STACK_LEAF_VERSION,
                               sibling_hash=SIBLING, output_scriptpubkey=None)
    signature = sign(key, ring_seed, upper_seed, tx.context.digest(code, 0xffffffff), tree)
    record = dict(test_master_hex=key.hex(), ring_seed_hex=ring_seed.hex(),
                  upper_seed_hex=upper_seed.hex(), upper_root_hex=root.hex(),
                  signature_hex=signature.hex(), annex_hex=annex.hex() if annex is not None else "")
    return {**record, **replay(record, study_tree)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=PROFILES, default="bip")
    parser.add_argument("--generate", action="store_true", help="regenerate the complete signed vector")
    args = parser.parse_args()
    tree, vector, _ = PROFILES[args.profile]
    if args.generate:
        print(json.dumps(make_vector(args.profile), indent=2))
    else:
        stored = load_vector(vector)
        result = replay(stored, tree)
        if any(stored[key] != value for key, value in result.items()):
            raise ValueError("replayed spend differs from the published vector")
        print(json.dumps(result["measurements"], indent=2))
