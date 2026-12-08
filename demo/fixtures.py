"""Load the published and historical spend vectors relative to this checkout."""

import json
from pathlib import Path


VECTOR_DIR = Path(__file__).with_name("vectors")

# The compact Winternitz comparison vectors use this public FIPS recovery key.
WOTS_VECTOR_RECOVERY_KEY = bytes.fromhex(
    "66fa1856f6acfdf29fbe2db6daa20c4a54da294848e6acb00e438458615eae25"
)


def load_vector(name: str) -> dict:
    return json.loads((VECTOR_DIR / name).read_text())
