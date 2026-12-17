"""Build witness measurements from the checked-in Stwo study receipts."""

import csv
import json

from inline_repeat import compact_size
from sizes import witness_sizes


def stwo_witness(program, tagged, proof, proof_items, proof_prefixes):
    # The shared depth-zero P2MR layout uses one control byte and no annex.
    other_framing = proof_prefixes + len(compact_size(1)) + len(compact_size(proof_items + 2))
    return witness_sizes(program, proof, proof + 1, other_framing, tagged)


def stwo_benchmarks(studies):
    with (studies / "stark/zstd16/sizes.csv").open(newline="") as source:
        receipts = {row["example"]: row for row in csv.DictReader(source) if row["corpus"] == "Stwo"}
    ladder = json.loads((studies / "stark/ladder/sizes.json").read_text())
    macro_gsr = next(row for row in ladder if row["file"] == "stwo-gsr-plain.bin")
    proof = json.loads((studies / "declared-deque-results.json").read_text())["stwo"]["batch"]["proof_bytes"]
    # The pinned GSR spend has 56 proof items, each with a three-byte length.
    # See studies/stark/routines/README.md for the matched framing calculation.
    # Project encode_program(stwo-gsr-plain.bin) without GSR execution
    # reads. Includes the selector, decoded length and 3 schedule bytes.
    assert macro_gsr["decoded_sha256"] == "4099a5da3358e3f21c78481596778efa2d4d9613a3200b44805ac31fa58b82bf"
    gsr = stwo_witness(macro_gsr["decoded_bytes"], 15271, proof, 56, 56 * 3)
    for layout, label, ranked in (
        ("batch", "Recursive Stwo · batched", True),
        ("plain", "Recursive Stwo · plain-call control", False),
    ):
        receipt = receipts[layout]
        reg = stwo_witness(int(receipt["program_bytes"]), int(receipt["compact_item"]), proof, 1, len(compact_size(proof)))
        assert reg["witness"] == int(receipt["raw_witness"]) and reg["taggedWitness"] == int(receipt["compact_witness"])
        yield dict(label=label, group="Recursive Stwo", comparisonEligible=ranked, sizes=[reg, gsr, None],
                   study="guide/text/studies/stark/zstd16/README.html#why-the-batched-verifier-got-smaller")
