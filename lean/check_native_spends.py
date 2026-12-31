"""Replay the public Lean spend fixtures through the native C verifier."""

from contextlib import closing
from ctypes import byref
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
INTERPRETER = ROOT / "interpreter"
sys.path.insert(0, str(INTERPRETER))
sys.path.insert(0, str(ROOT / "web" / "wasm"))

from conformance import Differential, Host, Result, Scan, Span
from inline_repeat import compact_size
from p2mr_transport import resolve_program
from register_vm import DEQUE_LEAF_VERSION, RegisterResult, scan_program
from sample_common import txout
from script_vm import ScriptFailure, SighashContext, witness_size


def transaction_context(case, annex):
    # Authenticate against the supplied spent output, independently of the
    # program and control block that the witness claims to open.
    prevout = bytes(case["txid"]) + case["index"].to_bytes(4, "little")
    amount = int(case["inputAmount"])
    spent = bytes(case["spentScript"])
    sequence = case["sequence"].to_bytes(4, "little")
    outputs = tuple((int(o["amount"]), bytes(o["script"])) for o in case["outputs"])
    encoded = [txout(*output) for output in outputs]
    return SighashContext(
        case["version"], case["lockTime"], sha256(prevout).digest(),
        sha256(amount.to_bytes(8, "little")).digest(),
        sha256(compact_size(len(spent)) + spent).digest(), sha256(sequence).digest(),
        sha256(b"".join(encoded)).digest(), 0, DEQUE_LEAF_VERSION, annex,
        input_outpoint=prevout, input_amount=amount, input_scriptpubkey=spent,
        input_sequence=sequence, sha_single_output=sha256(encoded[0]).digest(), outputs=outputs,
    )


def check_native(cases):
    subprocess.run(["make", "native"], cwd=INTERPRETER, check=True)
    library = INTERPRETER / os.environ.get("BUILD", "build") / "libregister_native.so"
    with closing(Differential(library, use_openssl=True, native_curve=True)) as native:
        for case in cases:
            name = case["name"]
            items = list(map(bytes, case["witness"]))
            context = transaction_context(case, items[3] if len(items) == 4 else None)
            physical = witness_size(items)
            program = resolve_program(items[1], items[2], context, physical)
            if native.scan(program) != Scan.COMPLETE or scan_program(program)[2]:
                raise ValueError(f"{name}: signed program must execute without a SUCCESS marker")
            if physical != case["witnessBytes"] or context.digest(program, 0xffffffff) != bytes(case["sighash"]):
                raise ValueError(f"{name}: native host witness size or signature digest differs")
            # rs_verify_spend meters the physical witness, even for a compact leaf.
            wire = (Span * len(items))(*(Span.of(item) for item in items))
            decoded = None if program == items[1] else byref(Span.of(program))
            result = Result()
            if not native.spend(Host(context), wire, result, decoded):
                raise ValueError(f"{name}: native C rejected the signed spend")
            expected = RegisterResult(case["spent"], case["remaining"], case["dispatches"],
                                      case["hashCalls"], case["hashBlocks"])
            if result.report() != expected:
                raise ValueError(f"{name}: native C returned {result.report()}, expected {expected}")
            # The pooled entry takes decoded bytes and the transmitted length.
            def funded(ticks):
                return native.execute(program, items[:1], items[2], sighash_context=context,
                                      annex=context.annex, compute_ticks=ticks,
                                      physical_program_bytes=len(items[1]))

            if funded(case["spent"]).budget_remaining:
                raise ValueError(f"{name}: native C left ticks at exact funding")
            try:
                funded(case["spent"] - 1)
            except ScriptFailure:
                continue
            raise ValueError(f"{name}: native C accepted one tick short")
    print(f"Native C matched {len(cases)} public verification receipts.")
