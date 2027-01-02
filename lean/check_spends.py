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
from make_fixture import feature_tour
from lightning_samples import samples as lightning_samples
from policy_samples import samples as policy_samples
from signature_samples import samples as signature_samples
from wct_samples import samples as wct_samples
from inline_repeat import read_compact_size
from p2mr_transport import encode_program
from register_vm import DEQUE_LEAF_VERSION, Op, TICKS_PER_CU, input_allowance
from script_vm import witness_size
from fips205_spend import make_p2mr_transaction
from register_deque import ARRAY_FLAG, BankOp, Routine, bank_op, call_routine, deque_program
from register_encoding import policy_op, verify_equal
from register_policy import PolicyOp, word
from register_fips205 import emit
from sample_common import signed_sample
from check_native_spends import check_native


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


def alu_case():
    # Copy 3 from m0 to r0, then push 4. SUB and LT distinguish operand
    # order, while AND and BOOLAND distinguish bitwise and logical truth.
    cases = (
        (PolicyOp.ADD, 7), (PolicyOp.SUB, 1), (PolicyOp.NUMEQUAL, 0),
        (PolicyOp.LT, 0), (PolicyOp.AND, 0), (PolicyOp.OR, 7),
        (PolicyOp.XOR, 7), (PolicyOp.EQUAL, 0), (PolicyOp.BOOLAND, 1),
        (PolicyOp.BOOLOR, 1),
    )
    push = emit(Op.READ, 15, 8)
    body = push + policy_op(PolicyOp.MOVE, 0, 0x40) + push
    for op, expected in cases:
        body += policy_op(op, 1, 0x40, 0) + verify_equal(1, word(expected))
    program = deque_program([(8, 2)], body)
    tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    case = receipt("grouped-alu", signed_sample({}, program, word(3) + word(4), tx, None))
    assert (case["dispatches"], case["spent"]) == (23, 53)
    return case


def check_scan(tour):
    # Decoded programs need no witness or funding. Check the public
    # classification even when no execution receipt can be produced.
    programs = {
        "00": "complete",
        "0080f8": "invalid",          # both ALU fields are required
        "0080ff1f": "complete",      # last assigned slot
        "0080f820": "success-marker",
        "00804012": "complete",      # Boolean literal checked on execution
        "00b004": "success-marker",  # retired ADD
        "00bf15": "success-marker",  # retired MOVE
        "00b030": "success-marker",  # retired TXGET
        "00d0": "invalid",           # truncated family D
        "005400": "invalid",         # short Schnorr needs both operand bytes
        "00d05f": "invalid",         # extended source missing
        "00d037": "success-marker",  # reserved string ID
        "00d0405220": "complete",  # assigned field
        "00d04c": "invalid",       # OUTPUT_SCRIPT needs an index
        "00d04d": "complete",      # SPENDING_TOTAL
        "00d04e": "complete",      # TX_FEE
        "00d04f5220": "success-marker",
        deque_program([], b"", routines=(Routine(b"\xf0"),)).hex(): "success-marker",
        tour["programHex"]: "complete",
    }
    requests = "".join(json.dumps({"program": code}) + "\n" for code in programs)
    runner = ROOT / ".lake/build/bin/regscript_base"
    result = subprocess.run([runner, "--scan"], input=requests, text=True,
                            stdout=subprocess.PIPE, check=True)
    for (code, expected), line in zip(programs.items(), result.stdout.splitlines(), strict=True):
        if json.loads(line) != expected:
            raise ValueError(f"scan {code[:24]}: expected {expected}, got {line}")


def check_base(cases, modes, check_index=False, *, marker=False):
    fields = ("spent", "remaining", "dispatches", "hashCalls", "hashBlocks")
    rejected = dict.fromkeys(fields, 0) | {"ok": False, "balance": 0, "successMarker": False}
    checks = []
    for case in cases:
        request = base_request(case)
        expected = {field: case[field] for field in fields}
        expected["successMarker"] = marker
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
    failures = []
    requests = "".join(json.dumps(r) + "\n" for _, r, _ in checks)
    for mode, args in modes:
        result = subprocess.run([runner, *args], cwd=ROOT, check=True,
                                input=requests, stdout=subprocess.PIPE, text=True)
        mismatches = 0
        for (name, _, expected), line in zip(checks, result.stdout.splitlines(), strict=True):
            actual = json.loads(line)
            if actual != expected:
                mismatches += 1
                print(f"{mode} / {name}: returned {actual}, expected {expected}", file=sys.stderr)
        print(f"{mode} matched {len(checks) - mismatches}/{len(checks)} public verification receipts.")
        if mismatches:
            failures.append(f"{mode} ({mismatches})")
    if failures:
        raise SystemExit("Receipt mismatches in " + ", ".join(failures))


def compact_cases(cases):
    """Replay every smaller compact presentation with its own reservation."""
    for case in cases:
        name = case["name"]
        stream, program, *tail = map(bytes, case["witness"])
        item = encode_program(program)
        if item is None or len(item) >= len(program):
            continue
        witness = [stream, item, *tail]
        physical = witness_size(witness)
        ticks = TICKS_PER_CU * input_allowance(physical, program)
        if ticks < case["spent"]:
            raise ValueError(f"{name}: encoded spend exceeds its reservation")
        yield {**case, "name": "Zstd " + name, "witness": list(map(list, witness)),
               "witnessBytes": physical, "remaining": ticks - case["spent"]}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--nano-raw", action="store_true",
                     help="also expand the full witness circuit on every signed presentation")
    args = cli.parse_args()
    modes = [("Scheduled", []), ("Base", ["--base"]),
             ("Nano hash", ["--nano-hash"]), ("Nano frame and hash", ["--nano-frame"]),
             ("Nano verifier", ["--nano"]), ("Packed Nano", ["--nano-packed"])]
    raw_mode = ("Scalar Nano", ["--nano-raw"])
    subprocess.run(["lake", "build", "regscript_base", "replay_spends"], cwd=ROOT, check=True)
    # The exporters run the Python VM. Lean authenticates the witness, runs
    # the declared-bank program and compares each public receipt counter.
    cases = [receipt(name, data) for name, data in
             chain(wct_samples(), policy_samples(), signature_samples(),
                   lightning_samples(), introspection_samples())]
    tour = feature_tour()
    check_scan(tour)
    cases.append(receipt("feature-tour", tour))
    # ReplaySpends selects signature mutation checks by fixture name.
    required = {"fips", "fips-funded", "hybrid-fips", "fips-abs-height", "fips-abs-time",
                "shrincs-stateful", "shrincs-stateless", "signed-key-hash", "signed-key-hash-depth-zero",
                "fee-limit", "feature-tour"}
    missing = required - {case["name"] for case in cases}
    if missing:
        raise ValueError(f"Missing required spend fixtures: {sorted(missing)}")
    for header in ("bf1a", "bf0f"):
        # Four banks give a raw leaf the compact Zstd selector byte.
        program = deque_program([(1, 2)] * 4, bytes.fromhex(header), routines=(Routine(emit(Op.READ, 0, 1)),))
        tx = make_p2mr_transaction(program, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
        marker = receipt("early-bank-and-routine-" + header,
                         signed_sample({}, program, b"unused", tx, 7, allow_no_dispatch=True))
        check_base([marker], [*modes, raw_mode], check_index=True, marker=True)
    alu = alu_case()
    check_base([alu], [*modes, raw_mode])
    empty = deque_program([], b"")
    tx = make_p2mr_transaction(empty, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    check_base([receipt("empty-main", signed_sample({}, empty, b"", tx, 1, allow_no_dispatch=True))], [*modes, raw_mode])
    read = deque_program([], emit(Op.READ, 0, 1))
    tx = make_p2mr_transaction(read, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    ordinary = receipt("read-byte", signed_sample({}, read, b"Z", tx, 2))
    shared = deque_program([], call_routine(2), routines=[Routine(emit(Op.READ, 0, 1)), Routine(b""), Routine(b"")])
    tx = make_p2mr_transaction(shared, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    alias = receipt("read-through-alias", signed_sample({}, shared, b"Z", tx, None))
    # Both entry shapes are live before the first opcode. Overwrite an
    # interior fixed-width cell and keep the adjacent value unchanged.
    array = deque_program([(ARRAY_FLAG + 2, 3), (ARRAY_FLAG + 522, 2)], b"".join((
        bank_op(BankOp.READ, 0, 0, 1), verify_equal(0, bytes(2)),
        bank_op(BankOp.READ, 1, 0, 1), verify_equal(0, b""),
        emit(Op.READ, 0, 2), bank_op(BankOp.BWRITE, 0, 0, 1),
        bank_op(BankOp.READ, 0, 1, 1), verify_equal(1, 0),
        bank_op(BankOp.READ, 0, 1, 0), verify_equal(1, bytes(2)),
    )))
    tx = make_p2mr_transaction(array, leaf_version=DEQUE_LEAF_VERSION, sibling_hash=None)
    initialized = receipt("zero-filled-array", signed_sample({}, array, b"xy", tx, None))
    check_base([ordinary, alias, initialized], [modes[0], raw_mode], check_index=True)
    # Use one corpus for all resident verifiers. A newly assigned selector
    # can look like early success to an older scanner, even on a valid spend.
    compact = list(compact_cases(cases))
    if not {"Zstd fips-embedded", "Zstd wct", "Zstd feature-tour"} <= {case["name"] for case in compact}:
        raise ValueError("Missing compact SLH-DSA, WCT or feature tour coverage")
    all_cases = cases + compact
    check_native([alu, *all_cases])
    lines = "".join(json.dumps(case) + "\n" for case in all_cases)
    subprocess.run([ROOT / ".lake/build/bin/replay_spends"], input=lines, text=True, cwd=ROOT, check=True)
    print(f"Public Lean matched {len(cases)} raw and {len(compact)} compact Zstd spends.")
    check_base(all_cases, modes)
    # Packed.verify_eq proves the full scalar result for the same public
    # inputs. Expanding every gate at once can exhaust memory on signatures.
    if args.nano_raw:
        check_base(all_cases, [raw_mode])


if __name__ == "__main__":
    main()
