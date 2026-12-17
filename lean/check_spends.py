"""Check execution receipts and host facts for the current published Register Script spends in Lean.

Run python3 check_spends.py in the lean directory after lake build.
"""

import argparse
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
from register_vm import transaction_reservation, DEQUE_LEAF_VERSION, Op, TICKS_PER_CU, policy_op
from register_policy import PolicyOp
from fips205_spend import make_p2mr_transaction
from register_deque import ARRAY_FLAG, BankOp, bank_op, call_routine, deque_program
from register_fips205 import byte, emit
from sample_common import signed_sample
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


def base_request(case):
    def output(amount, script):
        return {"amount": int(amount), "script": bytes(script).hex()}

    tx_input = {"txid": bytes(case["txid"]).hex(), "index": case["index"],
                "spent": output(case["inputAmount"], case["spentScript"]),
                "sequence": case["sequence"]}
    return {"version": case["version"], "lockTime": case["lockTime"], "inputs": [tx_input],
            "outputs": [output(o["amount"], o["script"]) for o in case["outputs"]],
            "inputIndex": 0, "ticks": case["spent"] + case["remaining"],
            "witness": [bytes(item).hex() for item in case["witness"]]}


def check_base(cases, modes, check_index=False):
    fields = ("spent", "remaining", "dispatches", "hashCalls", "hashBlocks")
    rejected = dict.fromkeys(fields, 0) | {"ok": False, "balance": 0}
    checks = []
    for case in cases:
        request = base_request(case)
        expected = {field: case[field] for field in fields}
        checks.append((case["name"], request, expected | {"ok": True, "balance": case["remaining"]}))
        checks.append((case["name"] + " exact budget", request | {"ticks": case["spent"]},
                       expected | {"ok": True, "balance": 0, "remaining": 0}))
        checks.append((case["name"] + " short budget", request | {"ticks": case["spent"] - 1}, rejected))
        if case["name"] == "signed-key-hash":
            stream = bytearray.fromhex(request["witness"][0])
            stream[-1] ^= 1
            witness = [stream.hex(), *request["witness"][1:]]
            checks.append((case["name"] + " changed signature", request | {"witness": witness}, rejected))
        if check_index:
            checks.append((case["name"] + " missing input", request | {"inputIndex": 2}, rejected))
        changed = list(request["witness"])
        changed[1] += "00"
        checks.append((case["name"] + " changed program", request | {"witness": changed}, rejected))
    runner = ROOT / ".lake" / "build" / "bin" / "regscript_base"
    for mode, args in modes:
        result = subprocess.run([runner, *args], cwd=ROOT, check=True,
                                input="".join(json.dumps(r) + "\n" for _, r, _ in checks),
                                stdout=subprocess.PIPE, text=True)
        for (name, _, expected), line in zip(checks, result.stdout.splitlines(), strict=True):
            actual = json.loads(line)
            if actual != expected:
                raise ValueError(f"{name}: {mode} returned {actual}, expected {expected}")
        print(f"{mode} matched {len(checks)} public verification receipts.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--nano-raw", action="store_true", help="also run every signed fixture through the closed raw evaluator")
    args = cli.parse_args()
    modes = [("Base", []), ("Nano hash", ["--nano-hash"]), ("Nano frame and hash", ["--nano-frame"]),
             ("Nano verifier", ["--nano"])]
    raw_mode = ("Raw Nano", ["--nano-raw"])
    if args.nano_raw:
        modes.append(raw_mode)
    subprocess.run(["lake", "build", "regscript_base", "RegScript.ReleaseSpend", "RegScript.SLHSpec"], cwd=ROOT, check=True)
    # The exporters run the Python VM. Lean authenticates the witness, runs
    # the declared-bank program and compares each public receipt counter.
    cases = [receipt(name, data) for name, data in
             chain(wct_samples(), policy_samples(), signature_samples(),
                   lightning_samples(), introspection_samples())]
    # The VM charges the decoded program. The default CU contribution uses
    # the actual serialized witness, even when a small program grows in 4HALF.
    encoded_cases = []
    with TemporaryDirectory(prefix="regscript-spend-4h-") as tmp:
        parser = parse.build_parser(tmp)
        # The default entry authenticates the decoded leaf and signs its parent.
        ancestor = deque_program([], policy_op(PolicyOp.SIGSITE, 0, byte(7)) + call_routine(0)
                                 + emit(Op.READ, 0, 32) + emit(Op.VERIFY_EQUAL, 1, 0),
                                 routines=[policy_op(PolicyOp.SIGHASH_ANCESTOR_DEPTH_N, 1, 1)])
        tx = make_p2mr_transaction(ancestor, b"\x50annex", leaf_version=DEQUE_LEAF_VERSION)
        leaf = tx.context.tapleaf_hash(ancestor)
        digest = tx.context.ancestor_digest(leaf, tx.control_block, 1, 7)
        sample = receipt("ancestor", signed_sample({}, ancestor, digest, tx, None))
        stream, _, *tail = sample["witness"]
        packed = list(encode_program(ancestor, parser))
        check_base([sample, {**sample, "name": "4HALF ancestor", "witness": [stream, packed, *tail]}],
                   [modes[0]], check_index=True)
        for header in ("bf1a", "bf0f"):
            program = deque_program([(1, 2)], bytes.fromhex(header), routines=(emit(Op.READ, 0, 1),))
            tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
            marker = receipt("early-bank-and-routine-" + header, signed_sample({}, program, b"unused", tx, 4))
            packed = encode_program(program, parser)
            stream, _, *tail = marker["witness"]
            check_base([marker, {**marker, "name": "4HALF " + marker["name"], "witness": [stream, list(packed), *tail]}],
                       [modes[0], raw_mode], check_index=True)
        read = deque_program([], emit(Op.READ, 0, 1))
        tx = make_p2mr_transaction(read, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        ordinary = receipt("read-byte", signed_sample({}, read, b"Z", tx, 2))
        shared = deque_program([], call_routine(2), routines=[emit(Op.READ, 0, 1), b"", b""])
        tx = make_p2mr_transaction(shared, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        alias = receipt("read-through-alias", signed_sample({}, shared, b"Z", tx, None))
        # Both entry shapes are live before the first opcode. Overwrite an
        # interior fixed-width cell and keep the adjacent value unchanged.
        array = deque_program([(ARRAY_FLAG + 2, 3), (ARRAY_FLAG + 522, 2)], b"".join((
            bank_op(BankOp.READ, 0, 0, 1), emit(Op.VERIFY_EQUAL, 0, 0xff, 2, 0, 0),
            bank_op(BankOp.READ, 1, 0, 1), emit(Op.VERIFY_EQUAL, 0, 0xff, 0),
            emit(Op.READ, 0, 2), bank_op(BankOp.BWRITE, 0, 0, 1),
            bank_op(BankOp.READ, 0, 1, 1), emit(Op.VERIFY_EQUAL, 1, 0),
            bank_op(BankOp.READ, 0, 1, 0), emit(Op.VERIFY_EQUAL, 1, 0xff, 2, 0, 0),
        )))
        tx = make_p2mr_transaction(array, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        initialized = receipt("zero-filled-array", signed_sample({}, array, b"xy", tx, None))
        check_base([ordinary, alias, initialized], [modes[0], raw_mode], check_index=True)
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
    if not args.nano_raw:
        signed = [case for case in cases if case["name"] == "signed-key-hash"]
        check_base(signed, [raw_mode])
    check_base(cases, modes)
    lines = "".join(json.dumps(case) + "\n" for case in cases)
    subprocess.run(["lake", "env", "lean", "--run", "ReplaySpends.lean"],
                   input=lines, text=True, cwd=ROOT, check=True)
    print(f"Lean executed {raw} raw and {len(encoded_cases)} 4HALF spends; all signature digests, witness sizes and execution receipts matched.")


if __name__ == "__main__":
    main()
