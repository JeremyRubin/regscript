"""Replay the published positive-depth spends against Lean's concrete validator.

Run python3 check_spends.py in the lean directory after lake build.
"""

from itertools import chain
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "web" / "wasm"))

from policy_samples import samples as policy_samples
from signature_samples import samples as signature_samples
from wct_samples import samples as wct_samples
from inline_repeat import read_compact_size


def receipt(name, sample):
    context = sample["context"]
    prevout = bytes.fromhex(context["outpointHex"])
    output = bytes.fromhex(context["outputHex"])
    size, start = read_compact_size(output, 8, len(output))
    if len(prevout) != 36 or start + size != len(output):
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
        "outputAmount": str(int.from_bytes(output[:8], "little")),
        "outputScript": list(output[start:]),
        "witness": [list(bytes.fromhex(item)) for item in witness],
        "witnessBytes": sample["expected"]["witnessBytes"],
        "remaining": sample["expected"]["remaining"],
        "sighash": list(bytes.fromhex(sample["expected"]["sighashHex"])),
    }


def main():
    # These exporters execute the Python VM and compare its work with each
    # signed receipt. Lean receives the transaction and witness, and computes
    # the commitment, signature digest and work independently.
    cases = [receipt(name, data) for name, data in
             chain(wct_samples(), policy_samples(), signature_samples())]
    lines = "".join(json.dumps(case) + "\n" for case in cases)
    subprocess.run(["lake", "env", "lean", "--run", "ReplaySpends.lean"],
                   input=lines, text=True, cwd=ROOT, check=True)
    print(f"Both Lean checkers matched acceptance and remaining work for {len(cases)} signed spends.")


if __name__ == "__main__":
    main()
