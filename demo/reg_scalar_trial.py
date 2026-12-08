"""Replay a page-priced register leaf with 35 scalar WOTS+ chains per layer."""

import json

from fixtures import load_vector
from register_stream import replay
from register_vm import SCALAR_LEAF_VERSION


def replay_funded():
    vector = load_vector("studies/reg_scalar_spend.json")
    key = bytes.fromhex(vector["public_key_hex"])
    return replay(key, vector["funded"], leaf_version=SCALAR_LEAF_VERSION)


if __name__ == "__main__":
    print(json.dumps(replay_funded(), indent=2))
