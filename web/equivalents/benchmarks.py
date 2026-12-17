"""Build witness measurements from the checked-in Stwo study receipts."""

import csv
import json

from inline_repeat import compact_size
from sizes import witness_sizes


def stwo_witness(receipt, proof, proof_items, proof_prefixes):
    # The shared depth-zero P2MR layout uses one control byte and no annex.
    other_framing = proof_prefixes + len(compact_size(1)) + len(compact_size(proof_items + 2))
    sizes = witness_sizes(int(receipt["program_bytes"]), proof, proof + 1,
                          other_framing, int(receipt["compact_item"]))
    assert sizes["witness"] == int(receipt["raw_witness"])
    assert sizes["taggedWitness"] == int(receipt["compact_witness"])
    return sizes


def stwo_benchmarks(studies):
    with (studies / "stark/zstd16/sizes.csv").open(newline="") as source:
        receipts = {row["example"]: row for row in csv.DictReader(source) if row["corpus"] == "Stwo"}
    proof = json.loads((studies / "declared-deque-results.json").read_text())["stwo"]["batch"]["proof_bytes"]
    # The pinned GSR spend has 56 proof items, each with a three-byte length.
    # See studies/stark/routines/README.md for the matched framing calculation.
    gsr = stwo_witness(receipts["gsr"], proof, 56, 56 * 3)
    for layout, label, ranked in (
        ("batch", "Recursive Stwo · batched", True),
        ("plain", "Recursive Stwo · plain-call control", False),
    ):
        reg = stwo_witness(receipts[layout], proof, 1, len(compact_size(proof)))
        yield dict(label=label, group="Recursive Stwo", comparisonEligible=ranked, sizes=[reg, gsr, None],
                   study="guide/text/studies/stark/zstd16/README.html#why-the-batched-verifier-got-smaller")
