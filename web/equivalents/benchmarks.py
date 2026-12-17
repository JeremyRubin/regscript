"""Build witness measurements from the checked-in Stwo study receipts."""

import json

from inline_repeat import compact_size
from p2mr_transport import FOUR_H
from sizes import framed


def stwo_witness(program, stream, proof, proof_items, proof_prefixes):
    # The shared depth-zero P2MR layout uses one control byte and no annex.
    overhead = proof + proof_prefixes + framed(1) + len(compact_size(proof_items + 2))
    tagged = stream + len(FOUR_H)
    return dict(script=program, taggedProgram=tagged, arguments=proof,
                witness=overhead + framed(program), taggedWitness=overhead + framed(tagged))


def stwo_benchmarks(studies):
    receipts = json.loads((studies / "declared-deque-results.json").read_text())["stwo"]
    ladder = json.loads((studies / "stark/ladder/sizes.json").read_text())
    macro_gsr = next(row for row in ladder if row["file"] == "stwo-gsr-plain.bin")
    proof = receipts["batch"]["proof_bytes"]
    # The pinned GSR spend has 56 proof items, each with a three-byte length.
    # See studies/stark/routines/README.md for the matched framing calculation.
    gsr = stwo_witness(macro_gsr["decoded_bytes"], macro_gsr["stream_bytes"], proof, 56, 56 * 3)
    for layout, label, ranked in (
        ("batch", "Recursive Stwo · batched", True),
        ("plain_call", "Recursive Stwo · plain-call control", False),
    ):
        receipt = receipts[layout]
        assert receipt["proof_sha256"] == receipts["batch"]["proof_sha256"] and receipt["proof_bytes"] == proof
        reg = stwo_witness(receipt["program_bytes"], receipt["stream_bytes"], proof, 1, len(compact_size(proof)))
        yield dict(label=label, group="Recursive Stwo", comparisonEligible=ranked, sizes=[reg, gsr, None],
                   study="guide/text/studies/declared-deque-results.html#recursive-stwo")
