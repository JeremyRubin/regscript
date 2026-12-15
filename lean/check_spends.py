"""Check execution receipts and host facts for the current published Register Script spends in Lean.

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
from p2mr_transport import encode_program, parse
from register_vm import transaction_reservation, TICKS_PER_CU
from script_vm import witness_size
from tempfile import TemporaryDirectory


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
        "dispatches": sample["expected"]["dispatches"],
        "hashCalls": sample["expected"]["hashCalls"],
        "hashBlocks": sample["expected"]["hashBlocks"],
        "sighash": list(bytes.fromhex(sample["expected"]["sighashHex"])),
    }


def main():
    # The exporters run the Python VM. Lean authenticates the witness, runs
    # the declared-bank program and compares each public receipt counter.
    cases = [receipt(name, data) for name, data in
             chain(wct_samples(), policy_samples(), signature_samples(),
                   lightning_samples(), introspection_samples())]
    # The VM charges the decoded program. The default CU contribution uses
    # the actual serialized witness, even when a small program grows in ForHALF.
    encoded_cases = []
    with TemporaryDirectory(prefix="regscript-spend-4h-") as tmp:
        parser = parse.build_parser(tmp)
        for case in cases:
            if case["name"] not in {"signed-key-hash", "routine-two-signatures", "fips-funded"}:
                continue
            stream, original, *tail = map(bytes, case["witness"])
            item = encode_program(original, parser)
            witness = [stream, item, *tail]
            physical = witness_size(witness)
            ticks = TICKS_PER_CU * transaction_reservation([(physical, original)])
            if ticks < case["spent"]:
                raise ValueError(f'{case["name"]}: encoded spend exceeds its reservation')
            encoded_cases.append({**case, "witness": list(map(list, witness)),
                                  "witnessBytes": physical, "remaining": ticks - case["spent"]})
    raw = len(cases)
    cases.extend(encoded_cases)
    lines = "".join(json.dumps(case) + "\n" for case in cases)
    subprocess.run(["lake", "env", "lean", "--run", "ReplaySpends.lean"],
                   input=lines, text=True, cwd=ROOT, check=True)
    print(f"Lean executed {raw} raw and {len(encoded_cases)} ForHALF spends; all signature digests, witness sizes and execution receipts matched.")


if __name__ == "__main__":
    main()
