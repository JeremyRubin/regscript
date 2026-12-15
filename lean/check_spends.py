"""Check host facts for the current published raw Register Script spends in Lean.

Run python3 check_spends.py in the lean directory after lake build.
"""

from itertools import chain
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "web" / "wasm"))

from introspection_samples import samples as introspection_samples
from lightning_samples import samples as lightning_samples
from policy_samples import samples as policy_samples
from signature_samples import samples as signature_samples
from wct_samples import samples as wct_samples
from inline_repeat import read_compact_size


def receipt(name, sample):
    context = sample["context"]
    prevout = bytes.fromhex(context["outpointHex"])
    output = bytes.fromhex(context["outputHex"])
    outputs = []
    pos = 0
    while pos < len(output):
        size, start = read_compact_size(output, pos + 8, len(output))
        end = start + size
        if end > len(output):
            raise ValueError(f"{name}: truncated output script")
        outputs.append({"amount": str(int.from_bytes(output[pos:pos + 8], "little")),
                        "script": list(output[start:end])})
        pos = end
    if len(prevout) != 36 or not outputs:
        raise ValueError(f"{name}: malformed transaction fixture")

    witness = [sample["streamHex"], sample["programHex"], context["controlHex"]]
    if context["annexHex"]:
        witness.append(context["annexHex"])
    return {
        "name": name,
        "txid": list(prevout[:32]),
        "index": int.from_bytes(prevout[32:], "little"),
        "sequence": context["sequence"],
        "version": context["version"],
        "lockTime": context["lockTime"],
        "inputAmount": context["inputAmount"],
        "spentScript": list(bytes.fromhex(context["spentScriptHex"])),
        "outputs": outputs,
        "witness": [list(bytes.fromhex(item)) for item in witness],
        "witnessBytes": sample["expected"]["witnessBytes"],
        "spent": sample["expected"]["spent"],
        "remaining": sample["expected"]["remaining"],
        "sighash": list(bytes.fromhex(sample["expected"]["sighashHex"])),
    }


def main():
    # These exporters execute the Python VM and compare its work with each
    # signed receipt. Lean authenticates the raw witness and computes its
    # signature digest and single-input transaction reservation independently.
    cases = [receipt(name, data) for name, data in
             chain(wct_samples(), policy_samples(), signature_samples(),
                   lightning_samples(), introspection_samples())]
    lines = "".join(json.dumps(case) + "\n" for case in cases)
    subprocess.run(["lake", "env", "lean", "--run", "ReplaySpends.lean"],
                   input=lines, text=True, cwd=ROOT, check=True)
    print(f"Lean authenticated {len(cases)} raw spends and matched their digests, witness sizes and compute reservations.")


if __name__ == "__main__":
    main()
